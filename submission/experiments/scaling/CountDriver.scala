import java.nio.charset.StandardCharsets.UTF_8
import java.util.Base64

/** Read base64-encoded UTF-8 documents, run the instrumented converter, and
  * print "steps,output_length,peak,input_length". The output is also checked
  * against the copy's unmodified convert function (same patched object). */
object CountDriver {
  import CommonMarkCounted._

  private def input(bs: Array[Byte]): List[scalar] =
    decode_utf16(new String(bs, UTF_8).iterator.map(c => nat_of_integer(BigInt(c.toInt))).toList)

  private def output(xs: List[scalar]): Array[Byte] = {
    val cs = encode_utf16(xs).iterator.map(c => integer_of_nat(c).toInt.toChar).toArray
    new String(cs).getBytes(UTF_8)
  }

  def main(args: Array[String]): Unit = {
    val checkOutput = !args.contains("--no-check")
    val lines = scala.io.Source.stdin.getLines().toList
    for (line <- lines) {
      val bs = Base64.getDecoder.decode(line)
      val xs = input(bs)
      val (y, steps, peak) = CommonMarkStats.convertStats(xs)
      if (checkOutput) {
        val direct = convert(xs)
        if (direct != y) throw new IllegalStateException("instrumented output differs from convert")
      }
      val encoded = Base64.getEncoder.encodeToString(output(y))
      println(s"$encoded,$steps,${y.length},$peak,${xs.length}")
    }
    System.out.flush()
  }
}
