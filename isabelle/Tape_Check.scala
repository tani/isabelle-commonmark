// Test the independently exported finite-control normalization machine.
object Tape_Check {
  def main(args: Array[String]): Unit = {
    import LinearTape.*
    import java.nio.charset.StandardCharsets.UTF_8
    import java.util.Base64
    var count = 0
    for (line <- scala.io.Source.stdin.getLines()) {
      val source = new String(Base64.getDecoder.decode(line), UTF_8)
      val points = source.codePoints().toArray.toList.map(BigInt(_))
      val xs = points.map(Nat(_))
      val expected = CommonMark.normalize(points.map(CommonMark.Nat(_)))
        .map(CommonMark.integer_of_nat)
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
      require(control(state) == Finished())
      require(steps == xs.length + 1)
      require(result(state).map(integer_of_nat) == expected)
      count += 1
    }
    println(s"LinearTape: $count normalization cases and tape invariants passed")
  }
}
