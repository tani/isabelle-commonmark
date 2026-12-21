import java.nio.charset.StandardCharsets.UTF_8
import java.util.Base64
import scala.util.Using

/** Compare the independent Isabelle exports using only Markdown input. */
object Check {
  // Each exported module has its own HOL datatypes.
  private def dictionary(d: CommonMark.dictionary): BoundedDoc.dictionary = {
    def nat(n: CommonMark.nat) = BoundedDoc.Nat(CommonMark.integer_of_nat(n))
    d match {
      case CommonMark.Vacant() => BoundedDoc.Vacant()
      case CommonMark.Branch(l, lo, hi, xs, r) =>
        BoundedDoc.Branch(dictionary(l), nat(lo), nat(hi), xs.map(nat), dictionary(r))
    }
  }

  private lazy val data = {
    val tables = Using.resource(scala.io.Source.fromFile("cli/Unicode.txt", "US-ASCII")) { in =>
      UnicodeTables.read(in.getLines())
    }
    tables match {
      case CommonMark.Tables(a, b, c, d) =>
        BoundedDoc.Tables(dictionary(a), dictionary(b), dictionary(c), dictionary(d))
    }
  }

  private def document(points: List[BigInt]): Unit = {
    import BoundedDoc.*
    val src = points.map(Nat(_))
    val emitted = Iterator.unfold(word_start(src))(s => word_step(data, s)).flatten.toList
    val doc = decodeDoc(emitted)
    val direct = parse(data, src)
    require(emitted == encodeDoc(direct), "document machine mismatch")
    require(doc == direct, "tree or definition tape mismatch")
    val result = render(resolveRefs(doc))
    require(result == html(data, src), "pipeline mismatch")
    val cs = result.map(c => integer_of_nat(c).toInt).toArray
    println(Base64.getEncoder.encodeToString(new String(cs, 0, cs.length).getBytes(UTF_8)))
  }

  private def tape(points: List[BigInt]): Unit = {
    import LinearTape.*
    val xs = points.map(Nat(_))
    val expected = CommonMark.normalize(points.map(CommonMark.Nat(_))).map(CommonMark.integer_of_nat)
    val delta = (q: normState) => (a: normCell) => normDelta(q, a)
    var state = normStart[nat](xs)
    val bound = Nat(BigInt(xs.length + 1))
    var steps = 0
    var next = stepL(delta, state)
    while (next.nonEmpty) {
      state = next.get
      steps += 1
      require(tape_size(state) == bound && steps <= xs.length + 1)
      next = stepL(delta, state)
    }
    require(control(state) == Finished() && steps == xs.length + 1)
    require(result(state).map(integer_of_nat) == expected)
  }

  def main(args: Array[String]): Unit = {
    val tapeOnly = args.contains("--tape")
    var count = 0
    for (line <- scala.io.Source.stdin.getLines()) {
      val source = new String(Base64.getDecoder.decode(line), UTF_8)
      val points = source.codePoints().toArray.toList.map(BigInt(_))
      if (tapeOnly) tape(points) else document(points)
      count += 1
    }
    if (tapeOnly) println(s"LinearTape: $count normalization cases and tape invariants passed")
  }
}
