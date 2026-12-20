import java.nio.charset.StandardCharsets.UTF_8
import java.util.Base64
import scala.util.Using

/** UTF-8 transport and loading of static UCD / HTML5 data only. */
object Main {
  import CommonMark.*

  private def input(bs: Array[Byte]): List[nat] =
    new String(bs, UTF_8).codePoints().toArray.iterator.map(i => Nat(BigInt(i)): nat).toList

  private def output(xs: List[nat]): Array[Byte] = {
    val cs = xs.iterator.map(c => integer_of_nat(c).toInt).toArray
    new String(cs, 0, cs.length).getBytes(UTF_8)
  }

  private def readTables(): tables = {
    val stream = Option(getClass.getResourceAsStream("/Unicode.txt"))
      .getOrElse(new java.io.FileInputStream("Unicode.txt"))
    val groups = Using.resource(scala.io.Source.fromInputStream(stream, "US-ASCII")) { in =>
      in.getLines().map { row =>
        val fields = row.split(" ")
        (fields.head.toInt, fields.tail.iterator.map(s => Nat(BigInt(s)): nat).toList)
      }.toVector.groupMap(_._1)(_._2)
    }
    def load(i: Int): dictionary = {
      val rows = groups(i)
      def build(lo: Int, hi: Int): dictionary =
        if (lo >= hi) Vacant()
        else {
          val mid = (lo + hi) / 2
          val row = rows(mid)
          Branch(build(lo, mid), row.head, row(1), row.drop(2), build(mid + 1, hi))
        }
      build(0, rows.size)
    }
    Tables(load(0), load(1), load(2), load(3))
  }

  def main(args: Array[String]): Unit = {
    val data = readTables()
    def run(bs: Array[Byte]): Array[Byte] = {
      val src = input(bs)
      val result = html(data, src)
      if (args.contains("--check"))
        require(result == render(resolveRefs(parse(data, src))), "pipeline mismatch")
      output(result)
    }
    if (args.contains("--batch")) {
      scala.io.Source.stdin.getLines().foreach { line =>
        println(Base64.getEncoder.encodeToString(run(Base64.getDecoder.decode(line))))
      }
    } else if (args.contains("--tree")) {
      println(parse(data, input(System.in.readAllBytes())))
    } else System.out.write(run(System.in.readAllBytes()))
    System.out.flush()
  }
}
