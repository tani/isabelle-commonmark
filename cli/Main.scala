import java.nio.charset.StandardCharsets.UTF_8
import java.util.Base64

/** UTF-8 transport for the generated CommonMark converter and the observations
  * of its grammar. */
object Main {
  import CommonMark.*

  private def input(bs: Array[Byte]): List[scalar] =
    decode_utf16(new String(bs, UTF_8).iterator.map(c => nat_of_integer(BigInt(c.toInt))).toList)

  private def output(xs: List[scalar]): Array[Byte] = {
    val cs = encode_utf16(xs).iterator.map(c => integer_of_nat(c).toInt.toChar).toArray
    new String(cs).getBytes(UTF_8)
  }

  /** The converter. With `check`, the grammar is also run once with its stages
    * observed. The checker accepts only if the HTML of that run is the converter's,
    * if the document is the one read from the run, and if the document serializes,
    * by the formal output walk, to the same HTML. */
  private def run(check: Boolean, bs: Array[Byte]): Array[Byte] = {
    val src = input(bs)
    val html = convert(src)
    if (check) {
      val trace = run_observed(src)
      val doc = trace match {
        case Some(t) => tree_of_trace(t)
        case None => throw new IllegalStateException("the grammar has no derivation")
      }
      require(check_document(trace, doc, html), "derivation check failed")
    }
    output(html)
  }

  def main(args: Array[String]): Unit = {
    val check = args.contains("--check")
    if (args.contains("--batch")) {
      scala.io.Source.stdin.getLines().foreach { line =>
        println(Base64.getEncoder.encodeToString(run(check, Base64.getDecoder.decode(line))))
      }
    } else if (args.contains("--tree")) {
      parse_tree(input(System.in.readAllBytes())) match {
        case Some(doc) => println(doc)
        case None => throw new IllegalStateException("the grammar has no derivation")
      }
    } else System.out.write(run(check, System.in.readAllBytes()))
    System.out.flush()
  }
}
