import Scaling._

/** Driver for the exported counting evaluator and a literal dispatcher.
  * The dispatcher spends one step on every phrase node and on every guard
  * test of a ranked repetition, exactly the non-Finish transitions of the
  * compiled dispatch program on the lowered start phrase. */
object SyntheticDriver {
  import scala.collection.mutable

  sealed trait Frame[A, B, C]
  case class Node[A, B, C](p: phrase[A, B, C]) extends Frame[A, B, C]
  case class Loop[A, B, C](r: loop_rank[A], g: (A => Option[B]) => Boolean,
                           body: phrase[A, B, C]) extends Frame[A, B, C]

  def dispatchCount[A, B, C](cap: BigInt, start: phrase[A, B, C],
                             init: List[(A, (List[B], nat))]): (Long, Long, BigInt) = {
    val store = mutable.HashMap.empty[A, List[B]]
    init.foreach { case (i, (l, _)) => store.update(i, l) }
    var maxHeight = 0
    var steps = 0L
    var outLen = 0L
    var pc: List[Frame[A, B, C]] = Node(start) :: Nil
    def peekTops(i: A): Option[B] = store.get(i).flatMap(_.headOption)
    while (pc.nonEmpty) {
      steps += 1
      val head = pc.head
      val rest = pc.tail
      head match {
        case Node(p) => p match {
          case Silent() => pc = rest
          case Store(i, a) =>
            val l = store.getOrElse(i, Nil)
            if (BigInt(l.length) >= cap) throw new IllegalStateException("capacity exceeded")
            store.update(i, a :: l)
            val h = l.length + 1
            if (h > maxHeight) maxHeight = h
            pc = rest
          case Discard(i) =>
            val l = store.getOrElse(i, Nil)
            if (l.isEmpty) throw new IllegalStateException("underflow")
            store.update(i, l.tail)
            pc = rest
          case Yield(_) => outLen += 1; pc = rest
          case Follow(a, b) => pc = Node(a) :: Node(b) :: rest
          case Predict(f) => pc = Node(f(peekTops)) :: rest
          case Repeat(r, g, body) =>
            pc = if (g(peekTops)) Node(body) :: Loop(r, g, body) :: rest else rest
        }
        case Loop(r, g, body) =>
          pc = if (g(peekTops)) Node(body) :: Loop(r, g, body) :: rest else rest
      }
    }
    (steps, outLen, BigInt(maxHeight))
  }

  def natBig(x: nat): BigInt = integer_of_nat(x)

  def subsetCase(h: BigInt, n: BigInt, literal: Boolean): Unit = {
    val hn = nat_of_integer(h)
    val nn = nat_of_integer(n)
    val r = subset_steps(hn, nn).getOrElse(throw new IllegalStateException("no derivation"))
    val (c, lk) = (natBig(r._1), r._2)
    val (l, k) = (natBig(lk._1), natBig(lk._2))
    val expected = binomial(n, h)
    if (l != expected) throw new IllegalStateException(s"subset output length $l != $expected")
    var checked = ","
    if (literal) {
      val cap = 3 * (n + 1) - 2
      val d = dispatchCount[Boolean, Boolean, Unit](cap, subset_phrase(hn), subset_initial(nn))
      if (d._1 != c.toLong || BigInt(d._2) != l || d._3 != k)
        throw new IllegalStateException(s"subset dispatch mismatch h=$h n=$n: count=$c dispatch=${d._1} peak=$k/${d._3}")
      checked = ",true"
    }
    println(s"subset,$h,$n,$c,$l,$k$checked")
  }

  def squaringCase(n: BigInt, literal: Boolean): Unit = {
    val nn = nat_of_integer(n)
    val r = squaring_steps(nn).getOrElse(throw new IllegalStateException("no derivation"))
    val (c, lk) = (natBig(r._1), r._2)
    val (l, k) = (natBig(lk._1), natBig(lk._2))
    if (l != n * n) throw new IllegalStateException(s"squaring output length $l != ${n * n}")
    var checked = ","
    if (literal) {
      val cap = 3 * (n + 1) - 2
      val d = dispatchCount[sq_lane, Unit, Unit](cap, squaring_phrase(nn), squaring_initial(nn))
      if (d._1 != c.toLong || BigInt(d._2) != l || d._3 != k)
        throw new IllegalStateException(s"squaring dispatch mismatch n=$n: count=$c dispatch=${d._1} peak=$k/${d._3}")
      checked = ",true"
    }
    println(s"squaring,2,$n,$c,$l,$k$checked")
  }

  def binomial(n: BigInt, k: BigInt): BigInt = {
    if (k < 0 || k > n) BigInt(0)
    else {
      var r = BigInt(1)
      var i = BigInt(1)
      while (i <= k) { r = r * (n - k + i) / i; i += 1 }
      r
    }
  }

  def main(args: Array[String]): Unit = {
    println("family,h,n,steps,output_length,peak,literal_checked")
    val mode = if (args.nonEmpty) args(0) else "batch"
    if (mode == "sanity") {
      for (h <- 0 to 5; n <- 0 to 6) subsetCase(BigInt(h), BigInt(n), literal = true)
      for (n <- 0 to 10) squaringCase(BigInt(n), literal = true)
    } else if (mode == "params") {
      for (h <- 0 to 5)
        println(s"subset,$h,${natBig(subset_work(nat_of_integer(BigInt(h))))}," +
          s"${natBig(subset_multiplier(nat_of_integer(BigInt(h))))},$h")
    } else {
      val lines = scala.io.Source.stdin.getLines().filter(_.nonEmpty).toList
      for (line <- lines) {
        val parts = line.trim.split("\\s+")
        parts match {
          case Array("subset", h, n) => subsetCase(BigInt(h), BigInt(n), literal = false)
          case Array("squaring", n) => squaringCase(BigInt(n), literal = false)
          case _ => throw new IllegalArgumentException(line)
        }
      }
    }
    System.out.flush()
  }
}
