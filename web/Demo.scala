//> using scala "3.7.3"
//> using options "-no-indent"
import scala.scalajs.js.annotation.JSExportTopLevel
import CommonMark.*

object Demo {
  private var data: Option[tables] = None

  @JSExportTopLevel("loadTables")
  def loadTables(text: String): Unit = {
    data = Some(UnicodeTables.read(text.linesIterator))
  }

  @JSExportTopLevel("renderMarkdown")
  def renderMarkdown(text: String): String = {
    val input = List.newBuilder[nat]
    var i = 0
    while (i < text.length) {
      val cp = text.codePointAt(i)
      input += Nat(BigInt(cp))
      i += Character.charCount(cp)
    }
    val result = lbHtml(data.get, input.result())
    val out = new java.lang.StringBuilder
    result.foreach(c => out.appendCodePoint(integer_of_nat(c).toInt))
    out.toString
  }
}
