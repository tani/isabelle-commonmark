object LinearTape {

trait ord[A] {
  val `LinearTape.less_eq` : (A, A) => Boolean
  val `LinearTape.less` : (A, A) => Boolean
}
def less_eq[A](a : A, b : A)(implicit A: ord[A]) : Boolean =
  A.`LinearTape.less_eq`(a, b)
def less[A](a : A, b : A)(implicit A: ord[A]) : Boolean =
  A.`LinearTape.less`(a, b)
object ord {
  implicit def `LinearTape.ord_integer` : ord[BigInt] = new ord[BigInt] {
    val `LinearTape.less_eq` = (a : BigInt, b : BigInt) => a <= b
    val `LinearTape.less` = (a : BigInt, b : BigInt) => a < b
  }
}

abstract sealed class nat
final case class Nat(a : BigInt) extends nat

abstract sealed class num
final case class One() extends num
final case class Bit0(a : num) extends num
final case class Bit1(a : num) extends num

abstract sealed class motion
final case class MoveLeft() extends motion
final case class Stay() extends motion
final case class MoveRight() extends motion

abstract sealed class normCell
final case class ScalarCell(a : nat) extends normCell
final case class EndCell() extends normCell

abstract sealed class normState
final case class Fresh() extends normState
final case class AfterCR() extends normState
final case class Finished() extends normState

abstract sealed class instruction[A, B, C]
final case class Write[A, B, C](a : A, b : B, c : motion, d : Option[C]) extends
  instruction[A, B, C]

abstract sealed class configuration[A, B, C]
final case class Conf[A, B, C](a : A, b : List[B], c : List[B], d : List[C])
  extends configuration[A, B, C]

def integer_of_nat(x0 : nat) : BigInt = x0 match {
  case Nat(x) => x
}

def plus_nat(m : nat, n : nat) : nat =
  Nat(integer_of_nat(m) + integer_of_nat(n))

def one_nat : nat = Nat(BigInt(1))

def Suc(n : nat) : nat = plus_nat(n, one_nat)

def fold[A, B](f : A => B => B, x1 : List[A], s : B) : B = (f, x1, s) match {
  case (f, Nil, s) => s
  case (f, x :: xs, s) => fold[A, B](f, xs, (f(x))(s))
}

def rev[A](xs : List[A]) : List[A] =
  fold[A, List[A]](((a : A) => (b : List[A]) => a :: b), xs, Nil)

def nulla[A](x0 : List[A]) : Boolean = x0 match {
  case Nil => true
  case x :: xs => false
}

def foldl[A, B](f : A => B => A, a : A, x2 : List[B]) : A = (f, a, x2) match {
  case (f, a, Nil) => a
  case (f, a, x :: xs) => foldl[A, B](f, (f(a))(x), xs)
}

def foldr[A, B](f : A => B => B, xs : List[A], a : B) : B =
  foldl[B, A](((x : B) => (y : A) => (f(y))(x)), a, rev[A](xs))

def map[A, B](f : A => B, xs : List[A]) : List[B] =
  foldr[A, List[B]](((x : A) => ((a : List[B]) => f(x) :: a)), xs, Nil)

def less_eq_nat(m : nat, n : nat) : Boolean =
  integer_of_nat(m) <= integer_of_nat(n)

def equal_nat(m : nat, n : nat) : Boolean =
  integer_of_nat(m) == integer_of_nat(n)

def max[A : ord](a : A, b : A) : A =
  (less_eq[A](a, b) match { case true => b case false => a })

def nat_of_integer(k : BigInt) : nat = Nat(max[BigInt](BigInt(0), k))

def zero_nat : nat = Nat(BigInt(0))

def less_nat(m : nat, n : nat) : Boolean = integer_of_nat(m) < integer_of_nat(n)

def scalar(n : nat) : nat =
  (equal_nat(n, zero_nat) ||
     (less_eq_nat(nat_of_integer(BigInt(55296)), n) &&
        less_eq_nat(n, nat_of_integer(BigInt(57343))) ||
       less_nat(nat_of_integer(BigInt(1114111)), n)) match {
    case true => nat_of_integer(BigInt(65533)) case false => n })

def stepL[A, B,
           C](d : A => B => Option[instruction[A, B, C]],
               x1 : configuration[A, B, C]) : Option[configuration[A, B, C]]
  =
  (d, x1) match {
  case (d, Conf(q, l, Nil, out)) => None
  case (d, Conf(q, l, a :: r, out)) =>
    ((d(q))(a) match {
       case None => None
       case Some(Write(p, b, m, outOpt)) =>
         {
           val ys = (outOpt match {
                       case None => out
                       case Some(z) => z :: out
                     }) : (List[C]);
           (m match {
              case MoveLeft() =>
                (l match {
                   case Nil => None
                   case c :: cs =>
                     Some[configuration[A, B,
 C]](Conf[A, B, C](p, cs, c :: b :: r, ys))
                 })
              case Stay() =>
                Some[configuration[A, B, C]](Conf[A, B, C](p, l, b :: r, ys))
              case MoveRight() =>
                (nulla[B](r) match { case true => None
                  case false => Some[configuration[A, B,
            C]](Conf[A, B, C](p, b :: l, r, ys))
                  })
            })
         }
     })
}

def result[A, B, C](x0 : configuration[A, B, C]) : List[C] = x0 match {
  case Conf(q, l, r, out) => rev[C](out)
}

def control[A, B, C](x0 : configuration[A, B, C]) : A = x0 match {
  case Conf(q, l, r, out) => q
}

def length_tailrec[A](x0 : List[A], n : nat) : nat = (x0, n) match {
  case (Nil, n) => n
  case (x :: xs, n) => length_tailrec[A](xs, Suc(n))
}

def normDelta(x0 : normState,
               a : normCell) : Option[instruction[normState, normCell, nat]]
  =
  (x0, a) match {
  case (Finished(), a) => None
  case (Fresh(), EndCell()) =>
    Some[instruction[normState, normCell,
                      nat]](Write[normState, normCell,
                                   nat](Finished(), EndCell(), Stay(), None))
  case (AfterCR(), EndCell()) =>
    Some[instruction[normState, normCell,
                      nat]](Write[normState, normCell,
                                   nat](Finished(), EndCell(), Stay(), None))
  case (Fresh(), ScalarCell(c)) =>
    Some[instruction[normState, normCell,
                      nat]](Write[normState, normCell,
                                   nat]((equal_nat(c,
            nat_of_integer(BigInt(13))) match {
  case true => AfterCR() case false => Fresh() }),
 ScalarCell(c), MoveRight(),
 Some[nat]((equal_nat(c, nat_of_integer(BigInt(13))) match {
             case true => nat_of_integer(BigInt(10)) case false => scalar(c)
             }))))
  case (AfterCR(), ScalarCell(c)) =>
    Some[instruction[normState, normCell,
                      nat]](Write[normState, normCell,
                                   nat]((equal_nat(c,
            nat_of_integer(BigInt(13))) match {
  case true => AfterCR() case false => Fresh() }),
 ScalarCell(c), MoveRight(),
 (equal_nat(c, nat_of_integer(BigInt(10))) match { case true => None
   case false => Some[nat]((equal_nat(c, nat_of_integer(BigInt(13))) match {
                             case true => nat_of_integer(BigInt(10))
                             case false => scalar(c) }))
   })))
}

def normStart[A](xs : List[nat]) : configuration[normState, normCell, A] =
  Conf[normState, normCell,
        A](Fresh(), Nil,
            map[nat, normCell](((a : nat) => ScalarCell(a)), xs) ++
              List(EndCell()),
            Nil)

def size_list[A](xs : List[A]) : nat = length_tailrec[A](xs, zero_nat)

def tape_size[A, B, C](x0 : configuration[A, B, C]) : nat = x0 match {
  case Conf(q, l, r, out) => plus_nat(size_list[B](l), size_list[B](r))
}

} /* object LinearTape */
