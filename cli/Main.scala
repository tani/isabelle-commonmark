import java.nio.charset.StandardCharsets.UTF_8
import java.util.Base64

/** UTF-8 transport for the generated CommonMark converter. */
object Main {
  import FreshCommonMark.*

  private def input(bs: Array[Byte]): List[scalar] =
    decode_utf16(new String(bs, UTF_8).iterator.map(c => nat_of_integer(BigInt(c.toInt))).toList)

  private def output(xs: List[scalar]): Array[Byte] = {
    val cs = encode_utf16(xs).iterator.map(c => integer_of_nat(c).toInt.toChar).toArray
    new String(cs).getBytes(UTF_8)
  }

  def main(args: Array[String]): Unit = {
    val check = args.contains("--check")
    def run(bs: Array[Byte]): Array[Byte] = {
      val src = input(bs)
      val result =
        if (check) {
          val doc = parse_doc(src)
          val html = emit_doc(doc)
          require(check_derivation(src, doc, html), "derivation check failed")
          html
        } else convert(src)
      output(result)
    }
    if (args.contains("--batch")) {
      scala.io.Source.stdin.getLines().foreach { line =>
        println(Base64.getEncoder.encodeToString(run(Base64.getDecoder.decode(line))))
      }
    } else if (args.contains("--tree")) {
      println(parse_doc(input(System.in.readAllBytes())))
    } else System.out.write(run(System.in.readAllBytes()))
    System.out.flush()
  }
}
