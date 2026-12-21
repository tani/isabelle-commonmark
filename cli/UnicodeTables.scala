/** Decode the ordered UCD and entity rows for both JVM and Scala.js. */
object UnicodeTables {
  import CommonMark.*

  def read(lines: Iterator[String]): tables = {
    val groups = lines.map { row =>
      val fields = row.split(" ")
      (fields.head.toInt, fields.tail.iterator.map(s => Nat(BigInt(s)): nat).toList)
    }.toVector.groupMap(_._1)(_._2)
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
}
