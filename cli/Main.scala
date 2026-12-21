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

  def readTables(): tables = {
    val stream = Option(getClass.getResourceAsStream("/Unicode.txt"))
      .getOrElse(new java.io.FileInputStream("cli/Unicode.txt"))
    Using.resource(scala.io.Source.fromInputStream(stream, "US-ASCII")) { in =>
      UnicodeTables.read(in.getLines())
    }
  }

  def main(args: Array[String]): Unit = {
    val data = readTables()
    def run(bs: Array[Byte]): Array[Byte] = {
      val src = input(bs)
      val result = lbHtml(data, src)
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
