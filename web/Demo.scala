//> using scala "3.7.3"
//> using options "-no-indent"
import scala.scalajs.js.annotation.JSExportTopLevel
import FreshCommonMark.*

object Demo {
  @JSExportTopLevel("renderMarkdown")
  def renderMarkdown(text: String): String = {
    val input = List.newBuilder[nat]
    var i = 0
    while (i < text.length) {
      input += nat_of_integer(BigInt(text.charAt(i).toInt))
      i += 1
    }
    val result = encode_utf16(convert(decode_utf16(input.result())))
    val out = new java.lang.StringBuilder
    result.foreach(c => out.append(integer_of_nat(c).toInt.toChar))
    out.toString
  }
}
