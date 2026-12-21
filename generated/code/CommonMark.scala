object CommonMark {

abstract sealed class nat
final case class Nat(a : BigInt) extends nat

def integer_of_nat(x0 : nat) : BigInt = x0 match {
  case Nat(x) => x
}

def equal_nata(m : nat, n : nat) : Boolean =
  integer_of_nat(m) == integer_of_nat(n)

trait equal[A] {
  val `CommonMark.equal` : (A, A) => Boolean
}
def equal[A](a : A, b : A)(implicit A: equal[A]) : Boolean =
  A.`CommonMark.equal`(a, b)
object equal {
  implicit def `CommonMark.equal_list`[A : equal] : equal[List[A]] = new
    equal[List[A]] {
    val `CommonMark.equal` = (a : List[A], b : List[A]) => equal_lista[A](a, b)
  }
  implicit def `CommonMark.equal_nat` : equal[nat] = new equal[nat] {
    val `CommonMark.equal` = (a : nat, b : nat) => equal_nata(a, b)
  }
}

def eq[A : equal](a : A, b : A) : Boolean = equal[A](a, b)

def equal_lista[A : equal](x0 : List[A], x1 : List[A]) : Boolean = (x0, x1)
  match {
  case (Nil, x21 :: x22) => false
  case (x21 :: x22, Nil) => false
  case (x21 :: x22, y21 :: y22) => eq[A](x21, y21) && equal_lista[A](x22, y22)
  case (Nil, Nil) => true
}

abstract sealed class num
final case class One() extends num
final case class Bit0(a : num) extends num
final case class Bit1(a : num) extends num

def one_integera : BigInt = BigInt(1)

trait one[A] {
  val `CommonMark.one` : A
}
def one[A](implicit A: one[A]) : A = A.`CommonMark.one`
object one {
  implicit def `CommonMark.one_integer` : one[BigInt] = new one[BigInt] {
    val `CommonMark.one` = one_integera
  }
}

trait zero[A] {
  val `CommonMark.zero` : A
}
def zero[A](implicit A: zero[A]) : A = A.`CommonMark.zero`
object zero {
  implicit def `CommonMark.zero_integer` : zero[BigInt] = new zero[BigInt] {
    val `CommonMark.zero` = BigInt(0)
  }
}

trait ord[A] {
  val `CommonMark.less_eq` : (A, A) => Boolean
  val `CommonMark.less` : (A, A) => Boolean
}
def less_eq[A](a : A, b : A)(implicit A: ord[A]) : Boolean =
  A.`CommonMark.less_eq`(a, b)
def less[A](a : A, b : A)(implicit A: ord[A]) : Boolean =
  A.`CommonMark.less`(a, b)
object ord {
  implicit def `CommonMark.ord_integer` : ord[BigInt] = new ord[BigInt] {
    val `CommonMark.less_eq` = (a : BigInt, b : BigInt) => a <= b
    val `CommonMark.less` = (a : BigInt, b : BigInt) => a < b
  }
}

trait zero_neq_one[A] extends one[A] with zero[A] {
}
object zero_neq_one {
  implicit def `CommonMark.zero_neq_one_integer` : zero_neq_one[BigInt] = new
    zero_neq_one[BigInt] {
    val `CommonMark.zero` = BigInt(0)
    val `CommonMark.one` = one_integera
  }
}

abstract sealed class char
final case class Char(a : Boolean, b : Boolean, c : Boolean, d : Boolean,
                       e : Boolean, f : Boolean, g : Boolean, h : Boolean)
  extends char

abstract sealed class blockNode[A]
final case class Paragraph[A](a : A) extends blockNode[A]
final case class Header[A](a : nat, b : A) extends blockNode[A]
final case class Thematic[A]() extends blockNode[A]
final case class CodeBlock[A](a : List[nat], b : List[nat]) extends blockNode[A]
final case class RawBlock[A](a : List[nat]) extends blockNode[A]
final case class Quote[A](a : List[blockNode[A]]) extends blockNode[A]
final case class Listing[A](a : Option[nat], b : Boolean,
                             c : List[List[blockNode[A]]])
  extends blockNode[A]

abstract sealed class batch
final case class Batch(a : nat, b : Option[nat], c : Boolean,
                        d : List[List[blockNode[List[nat]]]])
  extends batch

abstract sealed class sum[A, B]
final case class Inl[A, B](a : A) extends sum[A, B]
final case class Inr[B, A](a : B) extends sum[A, B]

abstract sealed class action
final case class Keep(a : List[nat]) extends action
final case class FinalLine(a : List[nat]) extends action
final case class CloseFence() extends action
final case class Leave() extends action

abstract sealed class line
final case class Line(a : nat, b : List[nat]) extends line

abstract sealed class siblings
final case class Siblings(a : List[blockNode[List[nat]]], b : Option[batch],
                           c : Boolean, d : Boolean, e : Boolean)
  extends siblings

abstract sealed class cursorB
final case class Cursor(a : siblings,
                         b : List[(List[nat], (List[nat], List[nat]))],
                         c : List[List[nat]])
  extends cursorB

abstract sealed class delimiter
final case class Delim(a : nat, b : nat, c : Boolean, d : Boolean) extends
  delimiter

abstract sealed class spanNode[A]
final case class Plain[A](a : List[nat]) extends spanNode[A]
final case class InlineCode[A](a : List[nat]) extends spanNode[A]
final case class InlineHTML[A](a : List[nat]) extends spanNode[A]
final case class Break[A](a : Boolean) extends spanNode[A]
final case class Emphasis[A](a : Boolean, b : List[spanNode[A]]) extends
  spanNode[A]
final case class Link[A](a : Boolean, b : A, c : List[spanNode[A]]) extends
  spanNode[A]

abstract sealed class address
final case class Direct(a : (List[nat], List[nat])) extends address
final case class Indirect(a : List[nat]) extends address

abstract sealed class piece
final case class Node(a : spanNode[address]) extends piece
final case class Run(a : delimiter, b : nat) extends piece

abstract sealed class alphabet
final case class Alpha() extends alphabet
final case class AlNum() extends alphabet
final case class HSpace() extends alphabet
final case class Except(a : List[nat]) extends alphabet
final case class Among(a : List[nat]) extends alphabet

abstract sealed class pattern
final case class Lit(a : List[nat]) extends pattern
final case class Test(a : alphabet) extends pattern
final case class ThenP(a : pattern, b : pattern) extends pattern
final case class EitherP(a : pattern, b : pattern) extends pattern
final case class StarP(a : pattern) extends pattern
final case class Through(a : List[nat]) extends pattern

abstract sealed class frame
final case class QuoteFrame() extends frame
final case class ItemFrame(a : nat) extends frame

abstract sealed class dictionary
final case class Vacant() extends dictionary
final case class Branch(a : dictionary, b : nat, c : nat, d : List[nat],
                         e : dictionary)
  extends dictionary

abstract sealed class tables
final case class Tables(a : dictionary, b : dictionary, c : dictionary,
                         d : dictionary)
  extends tables

abstract sealed class bracket
final case class Bracket(a : List[nat], b : nat, c : Boolean, d : nat) extends
  bracket

abstract sealed class scanner
final case class Scan(a : List[nat], b : nat, c : List[piece], d : nat,
                       e : List[bracket], f : nat)
  extends scanner

abstract sealed class htmlEnd
final case class Verbatim() extends htmlEnd
final case class Until(a : List[nat]) extends htmlEnd
final case class UntilBlank() extends htmlEnd

abstract sealed class literal
final case class Indented() extends literal
final case class Fenced(a : nat, b : nat, c : nat, d : List[nat]) extends
  literal
final case class HtmlBlock(a : htmlEnd) extends literal

abstract sealed class opener
final case class BlankLine() extends opener
final case class Literal(a : literal) extends opener
final case class Quoted(a : line) extends opener
final case class Heading(a : nat, b : List[nat]) extends opener
final case class Underline(a : nat) extends opener
final case class RuleLine() extends opener
final case class Item(a : nat, b : Option[nat], c : nat, d : line) extends
  opener
final case class Prose() extends opener

abstract sealed class flow
final case class First() extends flow
final case class Second() extends flow
final case class Seq(a : flow, b : flow) extends flow
final case class Both(a : flow, b : flow) extends flow
final case class Each(a : flow) extends flow
final case class Normalize() extends flow
final case class Extract() extends flow
final case class Presence() extends flow
final case class BuildTree() extends flow
final case class Document() extends flow

abstract sealed class datum
final case class SourceD(a : List[nat]) extends datum
final case class BlocksD(a : List[blockNode[List[nat]]]) extends datum
final case class BlockD(a : blockNode[List[nat]]) extends datum
final case class TapeD(a : List[(List[nat], (List[nat], List[nat]))]) extends
  datum
final case class KeysD(a : List[List[nat]]) extends datum
final case class TreeD(a : blockNode[List[spanNode[address]]]) extends datum
final case class ForestD(a : List[blockNode[List[spanNode[address]]]]) extends
  datum
final case class DocumentD(a : (List[(List[nat], (List[nat], List[nat]))],
                                 List[blockNode[List[spanNode[address]]]]))
  extends datum
final case class PairD(a : datum, b : datum) extends datum

abstract sealed class ending
final case class RightParen() extends ending
final case class LineEnd() extends ending

abstract sealed class tagB
final case class ParaT() extends tagB
final case class HeadT(a : nat) extends tagB
final case class RuleT() extends tagB
final case class CodeT() extends tagB
final case class RawT() extends tagB
final case class QuoteT() extends tagB
final case class ListT(a : Option[nat], b : Boolean) extends tagB
final case class MoreT() extends tagB
final case class EndT() extends tagB
final case class LetterT(a : nat) extends tagB

abstract sealed class span_cell
final case class GlyphToken(a : nat) extends span_cell
final case class BeginText() extends span_cell
final case class EndPlain() extends span_cell
final case class EndCode() extends span_cell
final case class EndHTML() extends span_cell
final case class EndBreak(a : Boolean) extends span_cell
final case class EndEmph(a : Boolean) extends span_cell
final case class EndDirect(a : Boolean) extends span_cell
final case class EndIndirect(a : Boolean) extends span_cell
final case class BeginNodes() extends span_cell
final case class AddNode() extends span_cell
final case class BeginStack() extends span_cell
final case class AddPiece() extends span_cell
final case class BeginWidth() extends span_cell
final case class IncWidth() extends span_cell
final case class EndWidth(a : Boolean, b : Boolean, c : Boolean) extends
  span_cell

def id[A] : A => A = ((x : A) => x)

def plus_nat(m : nat, n : nat) : nat =
  Nat(integer_of_nat(m) + integer_of_nat(n))

def one_nat : nat = Nat(BigInt(1))

def Suc(n : nat) : nat = plus_nat(n, one_nat)

def comp[A, B, C](f : A => B, g : C => A) : C => B = ((x : C) => f(g(x)))

def fold[A, B](f : A => B => B, x1 : List[A], s : B) : B = (f, x1, s) match {
  case (f, Nil, s) => s
  case (f, x :: xs, s) => fold[A, B](f, xs, (f(x))(s))
}

def rev[A](xs : List[A]) : List[A] =
  fold[A, List[A]](((a : A) => (b : List[A]) => a :: b), xs, Nil)

def zipAcc[A, B](x0 : List[A], ys : List[B], acc : List[(A, B)]) : List[(A, B)]
  =
  (x0, ys, acc) match {
  case (Nil, ys, acc) => rev[(A, B)](acc)
  case (x :: xs, ys, acc) =>
    (ys match {
       case Nil => rev[(A, B)](acc)
       case y :: zs => zipAcc[A, B](xs, zs, (x, y) :: acc)
     })
}

def zip[A, B](xs : List[A], ys : List[B]) : List[(A, B)] =
  zipAcc[A, B](xs, ys, Nil)

def max[A : ord](a : A, b : A) : A =
  (less_eq[A](a, b) match { case true => b case false => a })

def minus_nat(m : nat, n : nat) : nat =
  Nat(max[BigInt](BigInt(0), integer_of_nat(m) - integer_of_nat(n)))

def zero_nat : nat = Nat(BigInt(0))

def drop[A](n : nat, x1 : List[A]) : List[A] = (n, x1) match {
  case (n, Nil) => Nil
  case (n, x :: xs) =>
    (equal_nata(n, zero_nat) match { case true => x :: xs
      case false => drop[A](minus_nat(n, one_nat), xs) })
}

def nulla[A](x0 : List[A]) : Boolean = x0 match {
  case Nil => true
  case x :: xs => false
}

def last[A](x0 : List[A]) : A = x0 match {
  case x :: xs =>
    (nulla[A](xs) match { case true => x case false => last[A](xs) })
}

def foldl[A, B](f : A => B => A, a : A, x2 : List[B]) : A = (f, a, x2) match {
  case (f, a, Nil) => a
  case (f, a, x :: xs) => foldl[A, B](f, (f(a))(x), xs)
}

def foldr[A, B](f : A => B => B, xs : List[A], a : B) : B =
  foldl[B, A](((x : B) => (y : A) => (f(y))(x)), a, rev[A](xs))

def maps[A, B](f : A => List[B], xs : List[A]) : List[B] =
  foldr[A, List[B]](((x : A) => ((a : List[B]) => f(x) ++ a)), xs, Nil)

def takeAcc[A](x0 : List[A], n : nat, acc : List[A]) : List[A] = (x0, n, acc)
  match {
  case (Nil, n, acc) => rev[A](acc)
  case (x :: xs, n, acc) =>
    (equal_nata(n, zero_nat) match { case true => rev[A](acc)
      case false => takeAcc[A](xs, minus_nat(n, one_nat), x :: acc) })
}

def take[A](n : nat, xs : List[A]) : List[A] = takeAcc[A](xs, n, Nil)

def thoseAcc[A](x0 : List[Option[A]], acc : List[A]) : Option[List[A]] =
  (x0, acc) match {
  case (Nil, acc) => Some[List[A]](rev[A](acc))
  case (x :: xs, acc) => (x match {
                            case None => None
                            case Some(y) => thoseAcc[A](xs, y :: acc)
                          })
}

def those[A](xs : List[Option[A]]) : Option[List[A]] = thoseAcc[A](xs, Nil)

def map_of[A : equal, B](x0 : List[(A, B)], k : A) : Option[B] = (x0, k) match {
  case (Nil, k) => None
  case ((l, v) :: ps, k) =>
    (eq[A](l, k) match { case true => Some[B](v)
      case false => map_of[A, B](ps, k) })
}

def separated(x0 : siblings) : Boolean = x0 match {
  case Siblings(x1, x2, x3, x4, x5) => x4
}

def seenB(x0 : siblings) : Boolean = x0 match {
  case Siblings(x1, x2, x3, x4, x5) => x3
}

def gapB(x0 : siblings) : Boolean = x0 match {
  case Siblings(x1, x2, x3, x4, x5) => x5
}

def separatedB(s : siblings) : Boolean = separated(s) || seenB(s) && gapB(s)

def pendingB(x0 : siblings) : Option[batch] = x0 match {
  case Siblings(x1, x2, x3, x4, x5) => x2
}

def doneB(x0 : siblings) : List[blockNode[List[nat]]] = x0 match {
  case Siblings(x1, x2, x3, x4, x5) => x1
}

def flushB(s : siblings) : List[blockNode[List[nat]]] =
  (pendingB(s) match {
     case None => doneB(s)
     case Some(Batch(_, start, tight, items)) =>
       Listing[List[nat]](start, tight,
                           rev[List[blockNode[List[nat]]]](items)) ::
         doneB(s)
   })

def addB(s : siblings, v : Option[blockNode[List[nat]]]) : siblings =
  Siblings((v match {
              case None => flushB(s)
              case Some(b) => b :: flushB(s)
            }),
            None, true, separatedB(s), false)

def nat_of_integer(k : BigInt) : nat = Nat(max[BigInt](BigInt(0), k))

def content(x0 : line) : List[nat] = x0 match {
  case Line(x1, x2) => x2
}

def length_tailrec[A](x0 : List[A], n : nat) : nat = (x0, n) match {
  case (Nil, n) => n
  case (x :: xs, n) => length_tailrec[A](xs, Suc(n))
}

def size_list[A](xs : List[A]) : nat = length_tailrec[A](xs, zero_nat)

def map_option[A, B](f : A => B, x1 : Option[A]) : Option[B] = (f, x1) match {
  case (f, None) => None
  case (f, Some(x2)) => Some[B](f(x2))
}

def dropWhile[A](p : A => Boolean, x1 : List[A]) : List[A] = (p, x1) match {
  case (p, Nil) => Nil
  case (p, x :: xs) =>
    (p(x) match { case true => dropWhile[A](p, xs) case false => x :: xs })
}

def less_nat(m : nat, n : nat) : Boolean = integer_of_nat(m) < integer_of_nat(n)

def less_eq_nat(m : nat, n : nat) : Boolean =
  integer_of_nat(m) <= integer_of_nat(n)

def lower(c : nat) : nat =
  (less_eq_nat(nat_of_integer(BigInt(65)), c) &&
     less_eq_nat(c, nat_of_integer(BigInt(90))) match {
    case true => plus_nat(c, nat_of_integer(BigInt(32))) case false => c })

def letter(c : nat) : Boolean =
  less_eq_nat(nat_of_integer(BigInt(97)), lower(c)) &&
    less_eq_nat(lower(c), nat_of_integer(BigInt(122)))

def digit(c : nat) : Boolean =
  less_eq_nat(nat_of_integer(BigInt(48)), c) &&
    less_eq_nat(c, nat_of_integer(BigInt(57)))

def punct(c : nat) : Boolean =
  less_nat(nat_of_integer(BigInt(32)), c) &&
    (less_nat(c, nat_of_integer(BigInt(127))) && ! (letter(c) || digit(c)))

def member[A : equal](x0 : List[A], y : A) : Boolean = (x0, y) match {
  case (Nil, y) => false
  case (x :: xs, y) => eq[A](x, y) || member[A](xs, y)
}

def enclosed(x0 : List[nat], stop : nat, banned : List[nat], title : Boolean,
              esc : Boolean, acc : List[nat]) : Option[(List[nat], List[nat])]
  =
  (x0, stop, banned, title, esc, acc) match {
  case (Nil, stop, banned, title, esc, acc) => None
  case (c :: cs, stop, banned, title, esc, acc) =>
    (esc && punct(c) match {
      case true => enclosed(cs, stop, banned, title, false, c :: acc)
      case false => (equal_nata(c, stop) match {
                      case true => Some[(List[nat],
  List[nat])]((rev[nat](acc), cs))
                      case false => (member[nat](banned, c) ||
                                       title &&
 (equal_nata(c, nat_of_integer(BigInt(10))) &&
   equal_nata((dropWhile[nat](((ca : nat) =>
                                equal_nata(ca, nat_of_integer(BigInt(32))) ||
                                  equal_nata(ca, nat_of_integer(BigInt(9)))),
                               cs)
                 match {
                 case Nil => zero_nat
                 case ca :: _ => ca
               }),
               nat_of_integer(BigInt(10)))) match {
                                      case true => None
                                      case false => enclosed(cs, stop, banned,
                      title, equal_nata(c, nat_of_integer(BigInt(92))),
                      c :: acc)
                                      })
                      })
      })
}

def balanced(x0 : List[nat], d : nat, esc : Boolean,
              acc : List[nat]) : Option[(List[nat], List[nat])]
  =
  (x0, d, esc, acc) match {
  case (Nil, d, esc, acc) =>
    (equal_nata(d, zero_nat) match {
      case true => Some[(List[nat], List[nat])]((rev[nat](acc), Nil))
      case false => None })
  case (c :: cs, d, esc, acc) =>
    (esc && punct(c) match { case true => balanced(cs, d, false, c :: acc)
      case false => (less_eq_nat(c, nat_of_integer(BigInt(32))) ||
                       (equal_nata(c, nat_of_integer(BigInt(127))) ||
                         equal_nata(c, nat_of_integer(BigInt(41))) &&
                           equal_nata(d, zero_nat)) match {
                      case true => (equal_nata(d, zero_nat) match {
                                     case true => Some[(List[nat],
                 List[nat])]((rev[nat](acc), c :: cs))
                                     case false => None })
                      case false => balanced(cs,
      (equal_nata(c, nat_of_integer(BigInt(40))) match {
        case true => plus_nat(d, one_nat)
        case false => (equal_nata(c, nat_of_integer(BigInt(41))) match {
                        case true => minus_nat(d, one_nat) case false => d })
        }),
      equal_nata(c, nat_of_integer(BigInt(92))), c :: acc)
                      })
      })
}

def times_nat(m : nat, n : nat) : nat =
  Nat(integer_of_nat(m) * integer_of_nat(n))

def entities(x0 : tables) : dictionary = x0 match {
  case Tables(x1, x2, x3, x4) => x4
}

def hexDigit(c : nat) : nat =
  (digit(c) match { case true => minus_nat(c, nat_of_integer(BigInt(48)))
    case false => (less_eq_nat(nat_of_integer(BigInt(97)), lower(c)) &&
                     less_eq_nat(lower(c), nat_of_integer(BigInt(102))) match {
                    case true => minus_nat(lower(c), nat_of_integer(BigInt(87)))
                    case false => nat_of_integer(BigInt(16)) })
    })

def scalar(n : nat) : nat =
  (equal_nata(n, zero_nat) ||
     (less_eq_nat(nat_of_integer(BigInt(55296)), n) &&
        less_eq_nat(n, nat_of_integer(BigInt(57343))) ||
       less_nat(nat_of_integer(BigInt(1114111)), n)) match {
    case true => nat_of_integer(BigInt(65533)) case false => n })

def number(b : nat, ds : List[nat]) : nat =
  foldl[nat, nat](((n : nat) => (d : nat) =>
                    plus_nat(times_nat(b, n), hexDigit(d))),
                   zero_nat, ds)

def whileAcc[A](x0 : List[A], p : A => Boolean, acc : List[A]) : List[A] =
  (x0, p, acc) match {
  case (Nil, p, acc) => rev[A](acc)
  case (x :: xs, p, acc) =>
    (p(x) match { case true => whileAcc[A](xs, p, x :: acc)
      case false => rev[A](acc) })
}

def takeWhile[A](p : A => Boolean, xs : List[A]) : List[A] =
  whileAcc[A](xs, p, Nil)

def tl[A](x0 : List[A]) : List[A] = x0 match {
  case Nil => Nil
  case x21 :: x22 => x22
}

def numeric(base : nat, limit : nat,
             xs : List[nat]) : Option[(List[nat], List[nat])]
  =
  {
    val ds =
      takeWhile[nat](((d : nat) => less_nat(hexDigit(d), base)),
                      take[nat](limit, xs)) : (List[nat])
    val ys = drop[nat](size_list[nat](ds), xs) : (List[nat]);
    (! (nulla[nat](ds)) &&
       equal_nata((ys match {
                     case Nil => zero_nat
                     case c :: _ => c
                   }),
                   nat_of_integer(BigInt(59))) match {
      case true => Some[(List[nat],
                          List[nat])]((List(scalar(number(base, ds))),
tl[nat](ys)))
      case false => None })
  }

def lookupD(x0 : dictionary, k : nat) : Option[List[nat]] = (x0, k) match {
  case (Vacant(), k) => None
  case (Branch(l, a, b, v, r), k) =>
    (less_nat(k, a) match { case true => lookupD(l, k)
      case false => (less_nat(b, k) match { case true => lookupD(r, k)
                      case false => Some[List[nat]](v) })
      })
}

def entity(t : tables, xs : List[nat]) : Option[(List[nat], List[nat])] =
  (equal_nata((xs match {
                 case Nil => zero_nat
                 case c :: _ => c
               }),
               nat_of_integer(BigInt(35))) match {
    case true => (equal_nata(lower((tl[nat](xs) match {
                                      case Nil => zero_nat
                                      case c :: _ => c
                                    })),
                              nat_of_integer(BigInt(120))) match {
                   case true => numeric(nat_of_integer(BigInt(16)),
 nat_of_integer(BigInt(6)), drop[nat](nat_of_integer(BigInt(2)), xs))
                   case false => numeric(nat_of_integer(BigInt(10)),
  nat_of_integer(BigInt(7)), tl[nat](xs))
                   })
    case false => {
                    val name =
                      takeWhile[nat](((c : nat) => letter(c) || digit(c)),
                                      take[nat](nat_of_integer(BigInt(31)),
         xs)) : (List[nat])
                    val ys = drop[nat](size_list[nat](name), xs) : (List[nat]);
                    (equal_nata((ys match {
                                   case Nil => zero_nat
                                   case c :: _ => c
                                 }),
                                 nat_of_integer(BigInt(59))) match {
                      case true => map_option[List[nat],
       (List[nat],
         List[nat])](((v : List[nat]) => (v, tl[nat](ys))),
                      lookupD(entities(t),
                               foldl[nat, nat](((a : nat) =>
         ((b : nat) => plus_nat(times_nat(nat_of_integer(BigInt(128)), a), b))),
        zero_nat, name)))
                      case false => None })
                  }
    })

def decodeEsc(n : nat, t : tables, xs : List[nat], acc : List[nat]) : List[nat]
  =
  (equal_nata(n, zero_nat) match { case true => rev[nat](acc)
    case false => (xs match {
                     case Nil => rev[nat](acc)
                     case c :: cs =>
                       (equal_nata(c, nat_of_integer(BigInt(92))) &&
                          punct((cs match {
                                   case Nil => zero_nat
                                   case ca :: _ => ca
                                 })) match {
                         case true => decodeEsc(minus_nat(n, one_nat), t,
         tl[nat](cs), (cs match {
                         case Nil => zero_nat
                         case ca :: _ => ca
                       }) ::
                        acc)
                         case false => ((equal_nata(c,
             nat_of_integer(BigInt(38))) match {
  case true => entity(t, cs) case false => None })
  match {
  case None => decodeEsc(minus_nat(n, one_nat), t, cs, c :: acc)
  case Some((v, ys)) =>
    decodeEsc(minus_nat(n, one_nat), t, ys, rev[nat](v) ++ acc)
})
                         })
                   })
    })

def unescape(t : tables, xs : List[nat]) : List[nat] =
  decodeEsc(size_list[nat](xs), t, xs, Nil)

def guardP(b : Boolean) : Option[Unit] =
  (b match { case true => Some[Unit](()) case false => None })

def bind[A, B](x0 : Option[A], f : A => Option[B]) : Option[B] = (x0, f) match {
  case (None, f) => None
  case (Some(x), f) => f(x)
}

def destination(t : tables, xs : List[nat]) : Option[(List[nat], List[nat])] =
  bind[(List[nat], List[nat]),
        (List[nat],
          List[nat])]((equal_nata((xs match {
                                     case Nil => zero_nat
                                     case c :: _ => c
                                   }),
                                   nat_of_integer(BigInt(60))) match {
                        case true => enclosed(tl[nat](xs),
       nat_of_integer(BigInt(62)),
       List(nat_of_integer(BigInt(60)), nat_of_integer(BigInt(10))), false,
       false, Nil)
                        case false => balanced(xs, zero_nat, false, Nil) }),
                       ((a : (List[nat], List[nat])) =>
                         {
                           val (raw, ys) = a : ((List[nat], List[nat]));
                           bind[Unit,
                                 (List[nat],
                                   List[nat])](guardP(equal_nata((xs match {
                            case Nil => zero_nat
                            case c :: _ => c
                          }),
                          nat_of_integer(BigInt(60))) ||
                ! (nulla[nat](raw))),
        ((_ : Unit) => Some[(List[nat], List[nat])]((unescape(t, raw), ys))))
                         }))

def gap(xs : List[nat]) : List[nat] =
  {
    val ys =
      dropWhile[nat](((c : nat) =>
                       equal_nata(c, nat_of_integer(BigInt(32))) ||
                         equal_nata(c, nat_of_integer(BigInt(9)))),
                      xs) : (List[nat]);
    (equal_nata((ys match {
                   case Nil => zero_nat
                   case c :: _ => c
                 }),
                 nat_of_integer(BigInt(10))) match {
      case true => dropWhile[nat](((c : nat) =>
                                    equal_nata(c, nat_of_integer(BigInt(32))) ||
                                      equal_nata(c, nat_of_integer(BigInt(9)))),
                                   tl[nat](ys))
      case false => ys })
  }

def finish(x0 : ending, xs : List[nat]) : Option[List[nat]] = (x0, xs) match {
  case (RightParen(), xs) =>
    {
      val ys = gap(xs) : (List[nat]);
      (equal_nata((ys match {
                     case Nil => zero_nat
                     case c :: _ => c
                   }),
                   nat_of_integer(BigInt(41))) match {
        case true => Some[List[nat]](tl[nat](ys)) case false => None })
    }
  case (LineEnd(), xs) =>
    {
      val ys =
        dropWhile[nat](((c : nat) =>
                         equal_nata(c, nat_of_integer(BigInt(32))) ||
                           equal_nata(c, nat_of_integer(BigInt(9)))),
                        xs) : (List[nat]);
      (nulla[nat](ys) ||
         equal_nata((ys match {
                       case Nil => zero_nat
                       case c :: _ => c
                     }),
                     nat_of_integer(BigInt(10))) match {
        case true => Some[List[nat]](tl[nat](ys)) case false => None })
    }
}

def titled(t : tables, e : ending, url : List[nat],
            xs : List[nat]) : Option[((List[nat], List[nat]), List[nat])]
  =
  bind[Unit,
        ((List[nat], List[nat]),
          List[nat])](guardP(equal_nata((xs match {
   case Nil => zero_nat
   case c :: _ => c
 }),
 nat_of_integer(BigInt(32))) ||
                               equal_nata((xs match {
     case Nil => zero_nat
     case c :: _ => c
   }),
   nat_of_integer(BigInt(9))) ||
                               (equal_nata((xs match {
      case Nil => zero_nat
      case c :: _ => c
    }),
    nat_of_integer(BigInt(10))) ||
                                 equal_nata((xs match {
       case Nil => zero_nat
       case c :: _ => c
     }),
     nat_of_integer(BigInt(13))))),
                       ((_ : Unit) =>
                         {
                           val ys = gap(xs) : (List[nat])
                           val q = (ys match {
                                      case Nil => zero_nat
                                      case c :: _ => c
                                    }) : nat;
                           bind[Unit,
                                 ((List[nat], List[nat]),
                                   List[nat])](guardP(member[nat](List(nat_of_integer(BigInt(34)),
                                nat_of_integer(BigInt(39)),
                                nat_of_integer(BigInt(40))),
                           q)),
        ((_ : Unit) =>
          bind[(List[nat], List[nat]),
                ((List[nat], List[nat]),
                  List[nat])](enclosed(tl[nat](ys),
(equal_nata(q, nat_of_integer(BigInt(40))) match {
  case true => nat_of_integer(BigInt(41)) case false => q }),
List(q), true, false, Nil),
                               ((a : (List[nat], List[nat])) =>
                                 {
                                   val (raw, zs) = a : ((List[nat], List[nat]));
                                   bind[List[nat],
 ((List[nat], List[nat]),
   List[nat])](finish(e, zs),
                ((rest : List[nat]) =>
                  Some[((List[nat], List[nat]),
                         List[nat])](((url, unescape(t, raw)), rest))))
                                 }))))
                         }))

def retry[A](x : Option[A], f : Unit => Option[A]) : Option[A] =
  (x match {
     case None => f(())
     case Some(a) => Some[A](a)
   })

def linkBody(t : tables, e : ending,
              xs : List[nat]) : Option[((List[nat], List[nat]), List[nat])]
  =
  bind[(List[nat], List[nat]),
        ((List[nat], List[nat]),
          List[nat])](destination(t, xs),
                       ((a : (List[nat], List[nat])) =>
                         {
                           val (url, ys) = a : ((List[nat], List[nat]));
                           retry[((List[nat], List[nat]),
                                   List[nat])](titled(t, e, url, ys),
        ((_ : Unit) =>
          map_option[List[nat],
                      ((List[nat], List[nat]),
                        List[nat])](((aa : List[nat]) => ((url, Nil), aa)),
                                     finish(e, ys))))
                         }))

def collapse(x0 : List[nat], pending : Boolean, acc : List[nat]) : List[nat] =
  (x0, pending, acc) match {
  case (Nil, pending, acc) => rev[nat](acc)
  case (c :: cs, pending, acc) =>
    (equal_nata(c, nat_of_integer(BigInt(32))) ||
       equal_nata(c, nat_of_integer(BigInt(9))) ||
       (equal_nata(c, nat_of_integer(BigInt(10))) ||
         equal_nata(c, nat_of_integer(BigInt(13)))) match {
      case true => collapse(cs, ! (nulla[nat](acc)), acc)
      case false => collapse(cs, false,
                              c :: (pending match {
                                     case true => nat_of_integer(BigInt(32)) ::
            acc
                                     case false => acc }))
      })
}

def folding(x0 : tables) : dictionary = x0 match {
  case Tables(x1, x2, x3, x4) => x3
}

def casefold(t : tables, c : nat) : List[nat] =
  (less_nat(c, nat_of_integer(BigInt(128))) match { case true => List(lower(c))
    case false => (lookupD(folding(t), c) match {
                     case None => List(c)
                     case Some(xs) => xs
                   })
    })

def label(t : tables, xs : List[nat]) : Option[(List[nat], List[nat])] =
  bind[Unit,
        (List[nat],
          List[nat])](guardP(equal_nata((xs match {
   case Nil => zero_nat
   case c :: _ => c
 }),
 nat_of_integer(BigInt(91)))),
                       ((_ : Unit) =>
                         bind[(List[nat], List[nat]),
                               (List[nat],
                                 List[nat])](enclosed(tl[nat](xs),
               nat_of_integer(BigInt(93)), List(nat_of_integer(BigInt(91))),
               false, false, Nil),
      ((a : (List[nat], List[nat])) =>
        {
          val (raw, ys) = a : ((List[nat], List[nat]));
          bind[Unit,
                (List[nat],
                  List[nat])](guardP(less_eq_nat(size_list[nat](raw),
          nat_of_integer(BigInt(999)))),
                               ((_ : Unit) =>
                                 {
                                   val key =
                                     collapse(maps[nat,
            nat](((aa : nat) => casefold(t, aa)), raw),
       false, Nil) : (List[nat]);
                                   bind[Unit,
 (List[nat],
   List[nat])](guardP(! (nulla[nat](key))),
                ((_ : Unit) => Some[(List[nat], List[nat])]((key, ys))))
                                 }))
        }))))

def referenceDef(t : tables,
                  xs : List[nat]) : Option[((List[nat], (List[nat], List[nat])),
     List[nat])]
  =
  bind[(List[nat], List[nat]),
        ((List[nat], (List[nat], List[nat])),
          List[nat])](label(t, drop[nat](size_list[nat](takeWhile[nat](((a : nat)
                                  =>
                                 equal_nata(nat_of_integer(BigInt(32)), a)),
                                take[nat](nat_of_integer(BigInt(3)), xs))),
  xs)),
                       ((a : (List[nat], List[nat])) =>
                         {
                           val (key, ys) = a : ((List[nat], List[nat]));
                           bind[Unit,
                                 ((List[nat], (List[nat], List[nat])),
                                   List[nat])](guardP(equal_nata((ys match {
                            case Nil => zero_nat
                            case c :: _ => c
                          }),
                          nat_of_integer(BigInt(58)))),
        ((_ : Unit) =>
          bind[((List[nat], List[nat]), List[nat]),
                ((List[nat], (List[nat], List[nat])),
                  List[nat])](linkBody(t, LineEnd(), gap(tl[nat](ys))),
                               ((aa : ((List[nat], List[nat]), List[nat])) =>
                                 {
                                   val (dest, zs) =
                                     aa : (((List[nat], List[nat]), List[nat]));
                                   Some[((List[nat], (List[nat], List[nat])),
  List[nat])](((key, dest), zs))
                                 }))))
                         }))

def rtrim(xs : List[nat]) : List[nat] =
  rev[nat](dropWhile[nat](((c : nat) =>
                            equal_nata(c, nat_of_integer(BigInt(32))) ||
                              equal_nata(c, nat_of_integer(BigInt(9))) ||
                              (equal_nata(c, nat_of_integer(BigInt(10))) ||
                                equal_nata(c, nat_of_integer(BigInt(13))))),
                           rev[nat](xs)))

def trim(xs : List[nat]) : List[nat] =
  rtrim(dropWhile[nat](((c : nat) =>
                         equal_nata(c, nat_of_integer(BigInt(32))) ||
                           equal_nata(c, nat_of_integer(BigInt(9))) ||
                           (equal_nata(c, nat_of_integer(BigInt(10))) ||
                             equal_nata(c, nat_of_integer(BigInt(13))))),
                        xs))

def definitions(n : nat, t : tables,
                 ds : List[(List[nat], (List[nat], List[nat]))],
                 xs : List[nat]) : (List[(List[nat], (List[nat], List[nat]))],
                                     List[nat])
  =
  (equal_nata(n, zero_nat) match { case true => (ds, trim(xs))
    case false => (referenceDef(t, xs) match {
                     case None => (ds, trim(xs))
                     case Some((d, a)) =>
                       definitions(minus_nat(n, one_nat), t, d :: ds, a)
                   })
    })

def joinLines(xs : List[List[nat]]) : List[nat] =
  (xs match {
     case Nil => Nil
     case x :: rest =>
       x ++ maps[List[nat],
                  nat](((a : List[nat]) => nat_of_integer(BigInt(10)) :: a),
                        rest)
   })

def collectDefs(t : tables, ds : List[(List[nat], (List[nat], List[nat]))],
                 acc : List[List[nat]]) : (List[(List[nat],
          (List[nat], List[nat]))],
    List[nat])
  =
  definitions(size_list[List[nat]](acc), t, ds, joinLines(rev[List[nat]](acc)))

def endParagraph(t : tables, ds : List[(List[nat], (List[nat], List[nat]))],
                  acc : List[List[nat]],
                  rest : List[List[nat]]) : (Option[blockNode[List[nat]]],
      (List[(List[nat], (List[nat], List[nat]))], List[List[nat]]))
  =
  {
    val (env, xs) =
      collectDefs(t, ds,
                   acc) : ((List[(List[nat], (List[nat], List[nat]))],
                            List[nat]));
    ((nulla[nat](xs) match { case true => None
       case false => Some[blockNode[List[nat]]](Paragraph[List[nat]](xs)) }),
      (env, rest))
  }

def column(x0 : line) : nat = x0 match {
  case Line(x1, x2) => x1
}

def equal_option[A : equal](x0 : Option[A], x1 : Option[A]) : Boolean = (x0, x1)
  match {
  case (None, Some(x2)) => false
  case (Some(x2), None) => false
  case (Some(x2), Some(y2)) => eq[A](x2, y2)
  case (None, None) => true
}

def list_all[A](p : A => Boolean, x1 : List[A]) : Boolean = (p, x1) match {
  case (p, Nil) => true
  case (p, x :: xs) => p(x) && list_all[A](p, xs)
}

def skipCols(n : nat, l : line) : line =
  Line(plus_nat(column(l), n), drop[nat](n, content(l)))

def is_none[A](x0 : Option[A]) : Boolean = x0 match {
  case None => true
  case Some(x) => false
}

def apsnd[A, B, C](f : A => B, x1 : (C, A)) : (C, B) = (f, x1) match {
  case (f, (x, y)) => (x, f(y))
}

def divmod_integer(k : BigInt, l : BigInt) : (BigInt, BigInt) =
  (k == BigInt(0) match { case true => (BigInt(0), BigInt(0))
    case false => (BigInt(0) < l match {
                    case true => (BigInt(0) < k match {
                                   case true => ((k: BigInt) => (l: BigInt) =>
          l == 0 match { case true => (BigInt(0), k) case false => (k.abs /% l.abs) }).apply(k).apply(l)
                                   case false => {
           val (r, s) =
             ((k: BigInt) => (l: BigInt) =>
               l == 0 match { case true => (BigInt(0), k) case false => (k.abs /% l.abs) }).apply(k).apply(l) : ((BigInt,
                                  BigInt));
           (s == BigInt(0) match { case true => ((- r), BigInt(0))
             case false => ((- r) - BigInt(1), l - s) })
         }
                                   })
                    case false => (l == BigInt(0) match {
                                    case true => (BigInt(0), k)
                                    case false => apsnd[BigInt, BigInt,
                 BigInt](((a : BigInt) => (- a)),
                          (k < BigInt(0) match {
                            case true => ((k: BigInt) => (l: BigInt) =>
   l == 0 match { case true => (BigInt(0), k) case false => (k.abs /% l.abs) }).apply(k).apply(l)
                            case false => {
    val (r, s) =
      ((k: BigInt) => (l: BigInt) =>
        l == 0 match { case true => (BigInt(0), k) case false => (k.abs /% l.abs) }).apply(k).apply(l) : ((BigInt,
                           BigInt));
    (s == BigInt(0) match { case true => ((- r), BigInt(0))
      case false => ((- r) - BigInt(1), (- l) - s) })
  }
                            }))
                                    })
                    })
    })

def snd[A, B](x0 : (A, B)) : B = x0 match {
  case (x1, x2) => x2
}

def modulo_integer(k : BigInt, l : BigInt) : BigInt =
  snd[BigInt, BigInt](divmod_integer(k, l))

def modulo_nat(m : nat, n : nat) : nat =
  Nat(modulo_integer(integer_of_nat(m), integer_of_nat(n)))

def replicateAcc[A](n : nat, x : A, acc : List[A]) : List[A] =
  (equal_nata(n, zero_nat) match { case true => acc
    case false => replicateAcc[A](minus_nat(n, one_nat), x, x :: acc) })

def replicate[A](n : nat, x : A) : List[A] = replicateAcc[A](n, x, Nil)

def stripCols(x0 : List[nat], i : nat, n : nat) : line = (x0, i, n) match {
  case (Nil, i, n) => Line(i, Nil)
  case (c :: cs, i, n) =>
    (equal_nata(n, zero_nat) ||
       ! (equal_nata(c, nat_of_integer(BigInt(32))) ||
           equal_nata(c, nat_of_integer(BigInt(9)))) match {
      case true => Line(i, c :: cs)
      case false => {
                      val w =
                        (equal_nata(c, nat_of_integer(BigInt(9))) match {
                          case true => minus_nat(nat_of_integer(BigInt(4)),
          modulo_nat(i, nat_of_integer(BigInt(4))))
                          case false => one_nat }) : nat;
                      (less_nat(n, w) match {
                        case true => Line(plus_nat(i, n),
   replicate[nat](minus_nat(w, n), nat_of_integer(BigInt(32))) ++ cs)
                        case false => stripCols(cs, plus_nat(i, w),
         minus_nat(n, w))
                        })
                    }
      })
}

def strip(n : nat, l : line) : line = stripCols(content(l), column(l), n)

def listMarker(l : line, restricted : Boolean) : Option[opener] =
  {
    val p = strip(nat_of_integer(BigInt(3)), l) : line
    val xs = content(p) : (List[nat])
    val ds =
      takeWhile[nat](((a : nat) => digit(a)),
                      take[nat](nat_of_integer(BigInt(10)), xs)) : (List[nat])
    val k = size_list[nat](ds) : nat
    val c = (drop[nat](k, xs) match {
               case Nil => zero_nat
               case c :: _ => c
             }) : nat;
    bind[Unit,
          opener](guardP((equal_nata(k, zero_nat) match {
                           case true => member[nat](List(nat_of_integer(BigInt(45)),
                  nat_of_integer(BigInt(43)), nat_of_integer(BigInt(42))),
             c)
                           case false => less_eq_nat(k,
              nat_of_integer(BigInt(9))) &&
   member[nat](List(nat_of_integer(BigInt(46)), nat_of_integer(BigInt(41))), c)
                           })),
                   ((_ : Unit) =>
                     {
                       val start =
                         (equal_nata(k, zero_nat) match { case true => None
                           case false => Some[nat](number(nat_of_integer(BigInt(10)),
                   ds))
                           }) : Option[nat]
                       val q = skipCols(Suc(k), p) : line;
                       bind[Unit,
                             opener](guardP(nulla[nat](content(q)) ||
      (equal_nata((content(q) match {
                     case Nil => zero_nat
                     case ca :: _ => ca
                   }),
                   nat_of_integer(BigInt(32))) ||
        equal_nata((content(q) match {
                      case Nil => zero_nat
                      case ca :: _ => ca
                    }),
                    nat_of_integer(BigInt(9))))),
                                      ((_ : Unit) =>
{
  val r = strip(nat_of_integer(BigInt(5)), q) : line
  val pad =
    (list_all[nat](((ca : nat) =>
                     equal_nata(ca, nat_of_integer(BigInt(32))) ||
                       equal_nata(ca, nat_of_integer(BigInt(9)))),
                    content(r)) ||
       less_nat(nat_of_integer(BigInt(4)),
                 minus_nat(column(r), column(q))) match {
      case true => one_nat case false => minus_nat(column(r), column(q))
      }) : nat
  val body = strip(pad, q) : line;
  bind[Unit,
        opener](guardP(! restricted ||
                         (is_none[nat](start) ||
                           equal_option[nat](start, Some[nat](one_nat))) &&
                           ! (list_all[nat](((ca : nat) =>
      equal_nata(ca, nat_of_integer(BigInt(32))) ||
        equal_nata(ca, nat_of_integer(BigInt(9)))),
     content(body)))),
                 ((_ : Unit) =>
                   Some[opener](Item(c, start,
                                      plus_nat(minus_nat(column(q), column(l)),
        pad),
                                      body))))
}))
                     }))
  }

def of_bool[A : zero_neq_one](x0 : Boolean) : A = x0 match {
  case false => zero[A]
  case true => one[A]
}

def integer_of_char(x0 : char) : BigInt = x0 match {
  case Char(b0, b1, b2, b3, b4, b5, b6, b7) =>
    ((((((of_bool[BigInt](b7) * BigInt(2) + of_bool[BigInt](b6)) * BigInt(2) +
          of_bool[BigInt](b5)) *
          BigInt(2) +
         of_bool[BigInt](b4)) *
         BigInt(2) +
        of_bool[BigInt](b3)) *
        BigInt(2) +
       of_bool[BigInt](b2)) *
       BigInt(2) +
      of_bool[BigInt](b1)) *
      BigInt(2) +
      of_bool[BigInt](b0)
}

def nat_of_char(c : char) : nat = Nat(integer_of_char(c))

def map[A, B](f : A => B, xs : List[A]) : List[B] =
  foldr[A, List[B]](((x : A) => ((a : List[B]) => f(x) :: a)), xs, Nil)

def ascii(s : List[char]) : List[nat] =
  map[char, nat](((a : char) => nat_of_char(a)), s)

def verbatimTags : List[List[nat]] =
  map[List[char],
       List[nat]](((a : List[char]) => ascii(a)),
                   List(List(Char(false, false, false, false, true, true, true,
                                   false),
                              Char(false, true, false, false, true, true, true,
                                    false),
                              Char(true, false, true, false, false, true, true,
                                    false)),
                         List(Char(true, true, false, false, true, true, true,
                                    false),
                               Char(true, true, false, false, false, true, true,
                                     false),
                               Char(false, true, false, false, true, true, true,
                                     false),
                               Char(true, false, false, true, false, true, true,
                                     false),
                               Char(false, false, false, false, true, true,
                                     true, false),
                               Char(false, false, true, false, true, true, true,
                                     false)),
                         List(Char(true, true, false, false, true, true, true,
                                    false),
                               Char(false, false, true, false, true, true, true,
                                     false),
                               Char(true, false, false, true, true, true, true,
                                     false),
                               Char(false, false, true, true, false, true, true,
                                     false),
                               Char(true, false, true, false, false, true, true,
                                     false)),
                         List(Char(false, false, true, false, true, true, true,
                                    false),
                               Char(true, false, true, false, false, true, true,
                                     false),
                               Char(false, false, false, true, true, true, true,
                                     false),
                               Char(false, false, true, false, true, true, true,
                                     false),
                               Char(true, false, false, false, false, true,
                                     true, false),
                               Char(false, true, false, false, true, true, true,
                                     false),
                               Char(true, false, true, false, false, true, true,
                                     false),
                               Char(true, false, false, false, false, true,
                                     true, false))))

def splitGlyphs(x0 : List[nat], sep : nat, xs : List[nat],
                 acc : List[List[nat]]) : List[List[nat]]
  =
  (x0, sep, xs, acc) match {
  case (Nil, sep, xs, acc) => rev[List[nat]](rev[nat](xs) :: acc)
  case (c :: cs, sep, xs, acc) =>
    (equal_nata(c, sep) match {
      case true => splitGlyphs(cs, sep, Nil, rev[nat](xs) :: acc)
      case false => splitGlyphs(cs, sep, c :: xs, acc) })
}

def blockTags : List[List[nat]] =
  splitGlyphs(ascii(List(Char(true, false, false, false, false, true, true,
                               false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(true, true, false, false, false, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, false, false, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, false, false, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, true, true, false, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, false, false, false, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(true, true, false, false, false, true, true,
                                false),
                          Char(true, true, false, true, false, true, true,
                                false),
                          Char(true, false, false, false, true, true, true,
                                false),
                          Char(true, false, true, false, true, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, false, false, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(true, false, false, true, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, true, false, false, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, false, false, false, true, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, true, false, false, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, true, false, false, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, true, false, false, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(true, true, true, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, true, true, true,
                                false),
                          Char(false, false, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(true, true, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(false, true, true, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, true, false, false, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, true, false, false, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(true, true, true, false, false, true, true,
                                false),
                          Char(true, true, false, false, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, false, false, false, true, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, true, false, false, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(true, true, true, false, false, true, true,
                                false),
                          Char(true, false, true, false, true, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, true, false, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, true, false, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, true, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, true, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(true, false, false, false, true, true, false,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, false,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(true, true, false, false, true, true, false,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, false,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(true, false, true, false, true, true, false,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(false, true, true, false, true, true, false,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(false, true, true, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(true, true, true, false, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(true, true, false, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, true, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, true, true, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, true, true, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, true, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, true, true, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, true, true, true,
                                false),
                          Char(false, false, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, true, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, false, false, true, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, true, false, false, false, true, true,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(true, true, false, false, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, true, true, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, true, false, false, true, true, true,
                                false),
                          Char(true, false, true, false, true, true, true,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(true, false, true, true, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, false, false, true, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, true, false, false, false, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, true, false, false, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(true, false, false, true, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, true, true, false, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(true, true, true, true, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, false, false, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(false, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(true, false, false, true, false, true, true,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false),
                          Char(true, false, true, false, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(false, false, true, false, true, true, true,
                                false),
                          Char(false, true, false, false, true, true, true,
                                false),
                          Char(true, false, false, false, false, true, true,
                                false),
                          Char(true, true, false, false, false, true, true,
                                false),
                          Char(true, true, false, true, false, true, true,
                                false),
                          Char(false, false, false, false, false, true, false,
                                false),
                          Char(true, false, true, false, true, true, true,
                                false),
                          Char(false, false, true, true, false, true, true,
                                false))),
               nat_of_integer(BigInt(32)), Nil, Nil)

def tagName : pattern =
  ThenP(Test(Alpha()),
         StarP(EitherP(Test(AlNum()), Lit(List(nat_of_integer(BigInt(45)))))))

def hspaces : pattern = StarP(Test(HSpace()))

def gapP : pattern =
  ThenP(hspaces,
         EitherP(ThenP(Lit(List(nat_of_integer(BigInt(10)))), hspaces),
                  Lit(Nil)))

def closeTag : pattern =
  ThenP(Lit(ascii(List(Char(false, false, true, true, true, true, false, false),
                        Char(true, true, true, true, false, true, false,
                              false)))),
         ThenP(tagName, ThenP(gapP, Lit(List(nat_of_integer(BigInt(62)))))))

def quotedP(q : nat) : pattern =
  ThenP(Lit(List(q)), ThenP(StarP(Test(Except(List(q)))), Lit(List(q))))

def attrValue : pattern =
  EitherP(quotedP(nat_of_integer(BigInt(39))),
           EitherP(quotedP(nat_of_integer(BigInt(34))),
                    ThenP(Test(Except(List(nat_of_integer(BigInt(32)),
    nat_of_integer(BigInt(9)), nat_of_integer(BigInt(10)),
    nat_of_integer(BigInt(34)), nat_of_integer(BigInt(39)),
    nat_of_integer(BigInt(61)), nat_of_integer(BigInt(60)),
    nat_of_integer(BigInt(62)), nat_of_integer(BigInt(96))))),
                           StarP(Test(Except(List(nat_of_integer(BigInt(32)),
           nat_of_integer(BigInt(9)), nat_of_integer(BigInt(10)),
           nat_of_integer(BigInt(34)), nat_of_integer(BigInt(39)),
           nat_of_integer(BigInt(61)), nat_of_integer(BigInt(60)),
           nat_of_integer(BigInt(62)), nat_of_integer(BigInt(96)))))))))

def attrName : pattern =
  ThenP(EitherP(Test(Alpha()),
                 Test(Among(ascii(List(Char(true, true, true, true, true, false,
     true, false),
Char(false, true, false, true, true, true, false, false)))))),
         StarP(EitherP(Test(AlNum()),
                        Test(Among(ascii(List(Char(true, true, true, true, true,
            false, true, false),
       Char(false, true, true, true, false, true, false, false),
       Char(false, true, false, true, true, true, false, false),
       Char(true, false, true, true, false, true, false, false))))))))

def gap1 : pattern =
  EitherP(ThenP(ThenP(Test(HSpace()), StarP(Test(HSpace()))),
                 EitherP(ThenP(Lit(List(nat_of_integer(BigInt(10)))), hspaces),
                          Lit(Nil))),
           ThenP(Lit(List(nat_of_integer(BigInt(10)))), hspaces))

def attributeP : pattern =
  ThenP(gap1,
         ThenP(attrName,
                EitherP(ThenP(gapP,
                               ThenP(Lit(List(nat_of_integer(BigInt(61)))),
                                      ThenP(gapP, attrValue))),
                         Lit(Nil))))

def openTag : pattern =
  ThenP(Lit(List(nat_of_integer(BigInt(60)))),
         ThenP(tagName,
                ThenP(StarP(attributeP),
                       ThenP(gapP,
                              ThenP(EitherP(Lit(List(nat_of_integer(BigInt(47)))),
     Lit(Nil)),
                                     Lit(List(nat_of_integer(BigInt(62)))))))))

def through(x0 : List[nat], stop : List[nat]) : Option[List[nat]] = (x0, stop)
  match {
  case (Nil, stop) => None
  case (c :: cs, stop) =>
    (equal_lista[nat](take[nat](size_list[nat](stop), c :: cs), stop) match {
      case true => Some[List[nat]](drop[nat](size_list[nat](stop), c :: cs))
      case false => through(cs, stop) })
}

def repeatP(n : nat, f : (List[nat]) => Option[List[nat]],
             xs : List[nat]) : List[nat]
  =
  (equal_nata(n, zero_nat) match { case true => xs
    case false => (f(xs) match {
                     case None => xs
                     case Some(a) => repeatP(minus_nat(n, one_nat), f, a)
                   })
    })

def accepts(x0 : alphabet, c : nat) : Boolean = (x0, c) match {
  case (Alpha(), c) => letter(c)
  case (AlNum(), c) => letter(c) || digit(c)
  case (HSpace(), c) =>
    equal_nata(c, nat_of_integer(BigInt(32))) ||
      equal_nata(c, nat_of_integer(BigInt(9)))
  case (Except(xs), c) => ! (member[nat](xs, c))
  case (Among(xs), c) => member[nat](xs, c)
}

def readP(x0 : pattern, xs : List[nat]) : Option[List[nat]] = (x0, xs) match {
  case (Lit(p), xs) =>
    (equal_lista[nat](take[nat](size_list[nat](p), xs), p) match {
      case true => Some[List[nat]](drop[nat](size_list[nat](p), xs))
      case false => None })
  case (Test(a), xs) =>
    (xs match {
       case Nil => None
       case c :: cs =>
         (accepts(a, c) match { case true => Some[List[nat]](cs)
           case false => None })
     })
  case (ThenP(p, q), xs) =>
    bind[List[nat], List[nat]](readP(p, xs), ((a : List[nat]) => readP(q, a)))
  case (EitherP(p, q), xs) =>
    retry[List[nat]](readP(p, xs), ((_ : Unit) => readP(q, xs)))
  case (StarP(p), xs) =>
    Some[List[nat]](repeatP(size_list[nat](xs),
                             ((a : List[nat]) => readP(p, a)), xs))
  case (Through(stop), xs) => through(xs, stop)
}

def htmlStart(interrupt : Boolean, xs : List[nat]) : Option[htmlEnd] =
  (! (equal_nata((xs match {
                    case Nil => zero_nat
                    case c :: _ => c
                  }),
                  nat_of_integer(BigInt(60)))) match {
    case true => None
    case false => {
                    val closing =
                      equal_nata((tl[nat](xs) match {
                                    case Nil => zero_nat
                                    case c :: _ => c
                                  }),
                                  nat_of_integer(BigInt(47))) : Boolean
                    val ys =
                      drop[nat]((closing match {
                                  case true => nat_of_integer(BigInt(2))
                                  case false => one_nat }),
                                 xs) : (List[nat])
                    val name =
                      map[nat, nat](((a : nat) => lower(a)),
                                     takeWhile[nat](((c : nat) =>
              letter(c) || digit(c) ||
                equal_nata(c, nat_of_integer(BigInt(45)))),
             ys)) : (List[nat])
                    val zs = drop[nat](size_list[nat](name), ys) : (List[nat])
                    val boundary =
                      nulla[nat](zs) ||
                        (equal_nata((zs match {
                                       case Nil => zero_nat
                                       case c :: _ => c
                                     }),
                                     nat_of_integer(BigInt(32))) ||
                           equal_nata((zs match {
 case Nil => zero_nat
 case c :: _ => c
                                       }),
                                       nat_of_integer(BigInt(9))) ||
                          equal_nata((zs match {
case Nil => zero_nat
case c :: _ => c
                                      }),
                                      nat_of_integer(BigInt(62)))) : Boolean
                    val special =
                      member[List[nat]](verbatimTags, name) : Boolean;
                    (! closing && (special && boundary) match {
                      case true => Some[htmlEnd](Verbatim())
                      case false => (equal_lista[nat](take[nat](size_list[nat](ascii(List(Char(false,
                false, true, true, true, true, false, false),
           Char(true, false, false, false, false, true, false, false),
           Char(true, false, true, true, false, true, false, false),
           Char(true, false, true, true, false, true, false, false)))),
                         xs),
               ascii(List(Char(false, false, true, true, true, true, false,
                                false),
                           Char(true, false, false, false, false, true, false,
                                 false),
                           Char(true, false, true, true, false, true, false,
                                 false),
                           Char(true, false, true, true, false, true, false,
                                 false)))) match {
                                      case true => Some[htmlEnd](Until(ascii(List(Char(true,
        false, true, true, false, true, false, false),
   Char(true, false, true, true, false, true, false, false),
   Char(false, true, true, true, true, true, false, false)))))
                                      case false => (equal_lista[nat](take[nat](size_list[nat](ascii(List(Char(false,
                                false, true, true, true, true, false, false),
                           Char(true, true, true, true, true, true, false,
                                 false)))),
 xs),
                               ascii(List(Char(false, false, true, true, true,
        true, false, false),
   Char(true, true, true, true, true, true, false, false)))) match {
              case true => Some[htmlEnd](Until(ascii(List(Char(true, true, true,
                        true, true, true, false, false),
                   Char(false, true, true, true, true, true, false, false)))))
              case false => (equal_lista[nat](take[nat](size_list[nat](List(nat_of_integer(BigInt(60)),
                                     nat_of_integer(BigInt(33)))),
                 xs),
       List(nat_of_integer(BigInt(60)), nat_of_integer(BigInt(33)))) &&
                               letter((drop[nat](nat_of_integer(BigInt(2)), xs)
 match {
 case Nil => zero_nat
 case c :: _ => c
                                       })) match {
                              case true => Some[htmlEnd](Until(List(nat_of_integer(BigInt(62)))))
                              case false => (equal_lista[nat](take[nat](size_list[nat](ascii(List(Char(false,
                        false, true, true, true, true, false, false),
                   Char(true, false, false, false, false, true, false, false),
                   Char(true, true, false, true, true, false, true, false),
                   Char(true, true, false, false, false, false, true, false),
                   Char(false, false, true, false, false, false, true, false),
                   Char(true, false, false, false, false, false, true, false),
                   Char(false, false, true, false, true, false, true, false),
                   Char(true, false, false, false, false, false, true, false),
                   Char(true, true, false, true, true, false, true, false)))),
                                 xs),
                       ascii(List(Char(false, false, true, true, true, true,
false, false),
                                   Char(true, false, false, false, false, true,
 false, false),
                                   Char(true, true, false, true, true, false,
 true, false),
                                   Char(true, true, false, false, false, false,
 true, false),
                                   Char(false, false, true, false, false, false,
 true, false),
                                   Char(true, false, false, false, false, false,
 true, false),
                                   Char(false, false, true, false, true, false,
 true, false),
                                   Char(true, false, false, false, false, false,
 true, false),
                                   Char(true, true, false, true, true, false,
 true, false)))) match {
      case true => Some[htmlEnd](Until(ascii(List(Char(true, false, true, true,
                true, false, true, false),
           Char(true, false, true, true, true, false, true, false),
           Char(false, true, true, true, true, true, false, false)))))
      case false => (member[List[nat]](blockTags, name) &&
                       (boundary ||
                         equal_lista[nat](take[nat](size_list[nat](List(nat_of_integer(BigInt(47)),
                                 nat_of_integer(BigInt(62)))),
             zs),
   List(nat_of_integer(BigInt(47)), nat_of_integer(BigInt(62))))) match {
                      case true => Some[htmlEnd](UntilBlank())
                      case false => (! interrupt &&
                                       ((closing || ! special) &&
 equal_option[List[nat]](readP(EitherP(openTag, closeTag), rtrim(xs)),
                          Some[List[nat]](Nil))) match {
                                      case true => Some[htmlEnd](UntilBlank())
                                      case false => None })
                      })
      })
                              })
              })
                                      })
                      })
                  }
    })

def filter[A](p : A => Boolean, xs : List[A]) : List[A] =
  foldr[A, List[A]](((x : A) => (ys : List[A]) =>
                      (p(x) match { case true => x :: ys case false => ys })),
                     xs, Nil)

def thematic(xs : List[nat]) : Option[opener] =
  {
    val c = (xs match {
               case Nil => zero_nat
               case c :: _ => c
             }) : nat;
    (member[nat](List(nat_of_integer(BigInt(45)), nat_of_integer(BigInt(95)),
                       nat_of_integer(BigInt(42))),
                  c) &&
       (list_all[nat](((d : nat) =>
                        equal_nata(c, d) ||
                          (equal_nata(d, nat_of_integer(BigInt(32))) ||
                            equal_nata(d, nat_of_integer(BigInt(9))))),
                       xs) &&
         less_eq_nat(nat_of_integer(BigInt(3)),
                      size_list[nat](filter[nat](((a : nat) =>
           equal_nata(c, a)),
          xs)))) match {
      case true => Some[opener](RuleLine()) case false => None })
  }

def setext(active : Boolean, xs : List[nat]) : Option[opener] =
  {
    val c = (xs match {
               case Nil => zero_nat
               case c :: _ => c
             }) : nat;
    (active &&
       (member[nat](List(nat_of_integer(BigInt(61)),
                          nat_of_integer(BigInt(45))),
                     c) &&
         list_all[nat](((ca : nat) =>
                         equal_nata(ca, nat_of_integer(BigInt(32))) ||
                           equal_nata(ca, nat_of_integer(BigInt(9)))),
                        dropWhile[nat](((a : nat) => equal_nata(c, a)),
xs))) match {
      case true => Some[opener](Underline((equal_nata(c,
               nat_of_integer(BigInt(61))) match {
    case true => one_nat case false => nat_of_integer(BigInt(2)) })))
      case false => None })
  }

def fence(t : tables, indent : nat, xs : List[nat]) : Option[opener] =
  {
    val c = (xs match {
               case Nil => zero_nat
               case c :: _ => c
             }) : nat;
    bind[Unit,
          opener](guardP(equal_nata(c, nat_of_integer(BigInt(96))) ||
                           equal_nata(c, nat_of_integer(BigInt(126)))),
                   ((_ : Unit) =>
                     {
                       val k =
                         size_list[nat](takeWhile[nat](((a : nat) =>
                 equal_nata(c, a)),
                xs)) : nat
                       val info = drop[nat](k, xs) : (List[nat]);
                       bind[Unit,
                             opener](guardP(less_eq_nat(nat_of_integer(BigInt(3)),
                 k) &&
      (! (equal_nata(c, nat_of_integer(BigInt(96)))) ||
        ! (member[nat](info, nat_of_integer(BigInt(96)))))),
                                      ((_ : Unit) =>
Some[opener](Literal(Fenced(c, k, indent, unescape(t, trim(info)))))))
                     }))
  }

def peel(x0 : frame, l : line) : Option[line] = (x0, l) match {
  case (QuoteFrame(), l) =>
    {
      val p = strip(nat_of_integer(BigInt(3)), l) : line;
      (equal_nata((content(p) match {
                     case Nil => zero_nat
                     case c :: _ => c
                   }),
                   nat_of_integer(BigInt(62))) match {
        case true => Some[line](strip(one_nat, skipCols(one_nat, p)))
        case false => None })
    }
  case (ItemFrame(w), l) =>
    {
      val p = strip(w, l) : line;
      (equal_nata(column(p), plus_nat(column(l), w)) ||
         list_all[nat](((c : nat) =>
                         equal_nata(c, nat_of_integer(BigInt(32))) ||
                           equal_nata(c, nat_of_integer(BigInt(9)))),
                        content(p)) match {
        case true => Some[line](p) case false => None })
    }
}

def atx(xs : List[nat]) : Option[opener] =
  {
    val n =
      size_list[nat](takeWhile[nat](((a : nat) =>
                                      equal_nata(nat_of_integer(BigInt(35)),
          a)),
                                     xs)) : nat
    val ys = drop[nat](n, xs) : (List[nat])
    val body = rtrim(ys) : (List[nat])
    val cut =
      dropWhile[nat](((a : nat) => equal_nata(nat_of_integer(BigInt(35)), a)),
                      rev[nat](body)) : (List[nat]);
    (less_eq_nat(one_nat, n) &&
       (less_eq_nat(n, nat_of_integer(BigInt(6))) &&
         (nulla[nat](ys) ||
           (equal_nata((ys match {
                          case Nil => zero_nat
                          case c :: _ => c
                        }),
                        nat_of_integer(BigInt(32))) ||
             equal_nata((ys match {
                           case Nil => zero_nat
                           case c :: _ => c
                         }),
                         nat_of_integer(BigInt(9)))))) match {
      case true => Some[opener](Heading(n,
 trim((equal_nata((cut match {
                     case Nil => zero_nat
                     case c :: _ => c
                   }),
                   nat_of_integer(BigInt(32))) ||
         equal_nata((cut match {
                       case Nil => zero_nat
                       case c :: _ => c
                     }),
                     nat_of_integer(BigInt(9))) match {
        case true => rev[nat](cut) case false => body }))))
      case false => None })
  }

def openLine(t : tables, interrupt : Boolean, present : Boolean,
              l : line) : opener
  =
  {
    val p = strip(nat_of_integer(BigInt(4)), l) : line
    val xs = content(p) : (List[nat])
    val i = minus_nat(column(p), column(l)) : nat
    val active = interrupt && present : Boolean;
    (list_all[nat](((c : nat) =>
                     equal_nata(c, nat_of_integer(BigInt(32))) ||
                       equal_nata(c, nat_of_integer(BigInt(9)))),
                    content(p)) match {
      case true => BlankLine()
      case false => (less_eq_nat(nat_of_integer(BigInt(4)), i) match {
                      case true => (interrupt match { case true => Prose()
                                     case false => Literal(Indented()) })
                      case false => (retry[opener](map_option[line,
                       opener](((a : line) => Quoted(a)),
                                peel(QuoteFrame(), l)),
            ((_ : Unit) =>
              retry[opener](atx(xs),
                             ((_ : Unit) =>
                               retry[opener](fence(t, i, xs),
      ((_ : Unit) =>
        retry[opener](map_option[htmlEnd,
                                  opener](comp[literal, opener,
        htmlEnd](((a : literal) => Literal(a)),
                  ((a : htmlEnd) => HtmlBlock(a))),
   htmlStart(interrupt, xs)),
                       ((_ : Unit) =>
                         retry[opener](setext(active, xs),
((_ : Unit) =>
  retry[opener](thematic(xs), ((_ : Unit) => listMarker(l, active)))))))))))))
                                       match {
                                       case None => Prose()
                                       case Some(a) => id[opener].apply(a)
                                     })
                      })
      })
  }

def view(x0 : List[frame], l : line) : (line, Boolean) = (x0, l) match {
  case (Nil, l) => (l, true)
  case (f :: fs, l) => (peel(f, l) match {
                          case None => (l, false)
                          case Some(a) => view(fs, a)
                        })
}

def parseParagraph(x0 : List[List[nat]], t : tables, path : List[frame],
                    ds : List[(List[nat], (List[nat], List[nat]))],
                    acc : List[List[nat]]) : (Option[blockNode[List[nat]]],
       (List[(List[nat], (List[nat], List[nat]))], List[List[nat]]))
  =
  (x0, t, path, ds, acc) match {
  case (Nil, t, path, ds, acc) => endParagraph(t, ds, acc, Nil)
  case (x :: xs, t, path, ds, acc) =>
    {
      val (l, present) = view(path, Line(zero_nat, x)) : ((line, Boolean))
      val body =
        dropWhile[nat](((c : nat) =>
                         equal_nata(c, nat_of_integer(BigInt(32))) ||
                           equal_nata(c, nat_of_integer(BigInt(9))) ||
                           (equal_nata(c, nat_of_integer(BigInt(10))) ||
                             equal_nata(c, nat_of_integer(BigInt(13))))),
                        content(l)) : (List[nat]);
      (openLine(t, true, present, l) match {
         case BlankLine() => endParagraph(t, ds, acc, x :: xs)
         case Literal(_) => endParagraph(t, ds, acc, x :: xs)
         case Quoted(_) => endParagraph(t, ds, acc, x :: xs)
         case Heading(_, _) => endParagraph(t, ds, acc, x :: xs)
         case Underline(k) =>
           {
             val (env, txt) =
               collectDefs(t, ds,
                            acc) : ((List[(List[nat], (List[nat], List[nat]))],
                                     List[nat]));
             (nulla[nat](txt) match {
               case true => parseParagraph(xs, t, path, env, List(body))
               case false => (Some[blockNode[List[nat]]](Header[List[nat]](k,
                                    txt)),
                               (env, xs))
               })
           }
         case RuleLine() => endParagraph(t, ds, acc, x :: xs)
         case Item(_, _, _, _) => endParagraph(t, ds, acc, x :: xs)
         case Prose() => parseParagraph(xs, t, path, ds, body :: acc)
       })
    }
}

def equal_htmlEnd(x0 : htmlEnd, x1 : htmlEnd) : Boolean = (x0, x1) match {
  case (Until(x2), UntilBlank()) => false
  case (UntilBlank(), Until(x2)) => false
  case (Verbatim(), UntilBlank()) => false
  case (UntilBlank(), Verbatim()) => false
  case (Verbatim(), Until(x2)) => false
  case (Until(x2), Verbatim()) => false
  case (Until(x2), Until(y2)) => equal_lista[nat](x2, y2)
  case (UntilBlank(), UntilBlank()) => true
  case (Verbatim(), Verbatim()) => true
}

def list_ex[A](p : A => Boolean, x1 : List[A]) : Boolean = (p, x1) match {
  case (p, Nil) => false
  case (p, x :: xs) => p(x) || list_ex[A](p, xs)
}

def htmlCloses(x0 : htmlEnd, xs : List[nat]) : Boolean = (x0, xs) match {
  case (UntilBlank(), xs) => false
  case (Until(p), xs) => ! (is_none[List[nat]](through(xs, p)))
  case (Verbatim(), xs) =>
    list_ex[List[nat]](((s : List[nat]) =>
                         ! (is_none[List[nat]](through(map[nat,
                    nat](((a : nat) => lower(a)), xs),
                List(nat_of_integer(BigInt(60)), nat_of_integer(BigInt(47))) ++
                  (s ++ List(nat_of_integer(BigInt(62)))))))),
                        verbatimTags)
}

def literalAction(x0 : literal, l : line) : action = (x0, l) match {
  case (Indented(), l) =>
    {
      val p = strip(nat_of_integer(BigInt(4)), l) : line;
      (less_nat(column(p), plus_nat(column(l), nat_of_integer(BigInt(4)))) &&
         ! (list_all[nat](((c : nat) =>
                            equal_nata(c, nat_of_integer(BigInt(32))) ||
                              equal_nata(c, nat_of_integer(BigInt(9)))),
                           content(p))) match {
        case true => Leave() case false => Keep(content(p)) })
    }
  case (Fenced(c, k, indent, info), l) =>
    {
      val xs = content(strip(nat_of_integer(BigInt(3)), l)) : (List[nat])
      val w =
        size_list[nat](takeWhile[nat](((a : nat) => equal_nata(c, a)),
                                       xs)) : nat;
      (less_eq_nat(k, w) &&
         list_all[nat](((ca : nat) =>
                         equal_nata(ca, nat_of_integer(BigInt(32))) ||
                           equal_nata(ca, nat_of_integer(BigInt(9)))),
                        drop[nat](w, xs)) match {
        case true => CloseFence() case false => Keep(content(strip(indent, l)))
        })
    }
  case (HtmlBlock(e), l) =>
    (equal_htmlEnd(e, UntilBlank()) &&
       list_all[nat](((c : nat) =>
                       equal_nata(c, nat_of_integer(BigInt(32))) ||
                         equal_nata(c, nat_of_integer(BigInt(9)))),
                      content(l)) match {
      case true => Leave()
      case false => (htmlCloses(e, content(l)) match {
                      case true => FinalLine(content(l))
                      case false => Keep(content(l)) })
      })
}

def literalBody(x0 : List[List[nat]], path : List[frame], kind : literal,
                 firstLine : Option[line],
                 acc : List[List[nat]]) : (List[List[nat]], List[List[nat]])
  =
  (x0, path, kind, firstLine, acc) match {
  case (Nil, path, kind, firstLine, acc) => (acc, Nil)
  case (x :: xs, path, kind, firstLine, acc) =>
    {
      val (l, present) =
        (firstLine match {
           case None => view(path, Line(zero_nat, x))
           case Some(p) => (p, true)
         }) : ((line, Boolean));
      ((present match { case true => literalAction(kind, l)
         case false => Leave() })
         match {
         case Keep(s) => literalBody(xs, path, kind, None, s :: acc)
         case FinalLine(s) => (s :: acc, xs)
         case CloseFence() => (acc, xs)
         case Leave() => (acc, x :: xs)
       })
    }
}

def lineText(acc : List[List[nat]]) : List[nat] =
  maps[List[nat],
        nat](((s : List[nat]) => s ++ List(nat_of_integer(BigInt(10)))),
              rev[List[nat]](acc))

def literalLeaf(path : List[frame], kind : literal, l : line,
                 src : List[List[nat]]) : (blockNode[List[nat]],
    List[List[nat]])
  =
  (kind match {
     case Indented() =>
       {
         val (acc, _) =
           literalBody(src, path, kind, Some[line](l),
                        Nil) : ((List[List[nat]], List[List[nat]]))
         val body =
           dropWhile[List[nat]](((a : List[nat]) =>
                                  list_all[nat](((c : nat) =>
          equal_nata(c, nat_of_integer(BigInt(32))) ||
            equal_nata(c, nat_of_integer(BigInt(9)))),
         a)),
                                 acc) : (List[List[nat]]);
         (CodeBlock[List[nat]](Nil, lineText(body)),
           drop[List[nat]](size_list[List[nat]](body), src))
       }
     case Fenced(_, _, _, info) =>
       {
         val (acc, a) =
           literalBody(tl[List[nat]](src), path, kind, None,
                        Nil) : ((List[List[nat]], List[List[nat]]));
         (CodeBlock[List[nat]](info, lineText(acc)), a)
       }
     case HtmlBlock(_) =>
       {
         val (acc, a) =
           literalBody(src, path, kind, Some[line](l),
                        Nil) : ((List[List[nat]], List[List[nat]]));
         (RawBlock[List[nat]](lineText(acc)), a)
       }
   })

def leaf(t : tables, path : List[frame], opn : opener, l : line,
          ds : List[(List[nat], (List[nat], List[nat]))],
          src : List[List[nat]]) : (Option[blockNode[List[nat]]],
                                     (List[(List[nat], (List[nat], List[nat]))],
                                       List[List[nat]]))
  =
  (opn match {
     case BlankLine() =>
       parseParagraph(tl[List[nat]](src), t, path, ds,
                       List(dropWhile[nat](((c : nat) =>
     equal_nata(c, nat_of_integer(BigInt(32))) ||
       equal_nata(c, nat_of_integer(BigInt(9))) ||
       (equal_nata(c, nat_of_integer(BigInt(10))) ||
         equal_nata(c, nat_of_integer(BigInt(13))))),
    content(l))))
     case Literal(kind) =>
       {
         val (b, ys) =
           literalLeaf(path, kind, l,
                        src) : ((blockNode[List[nat]], List[List[nat]]));
         (Some[blockNode[List[nat]]](b), (ds, ys))
       }
     case Quoted(_) =>
       parseParagraph(tl[List[nat]](src), t, path, ds,
                       List(dropWhile[nat](((c : nat) =>
     equal_nata(c, nat_of_integer(BigInt(32))) ||
       equal_nata(c, nat_of_integer(BigInt(9))) ||
       (equal_nata(c, nat_of_integer(BigInt(10))) ||
         equal_nata(c, nat_of_integer(BigInt(13))))),
    content(l))))
     case Heading(k, txt) =>
       (Some[blockNode[List[nat]]](Header[List[nat]](k, txt)),
         (ds, tl[List[nat]](src)))
     case Underline(_) =>
       parseParagraph(tl[List[nat]](src), t, path, ds,
                       List(dropWhile[nat](((c : nat) =>
     equal_nata(c, nat_of_integer(BigInt(32))) ||
       equal_nata(c, nat_of_integer(BigInt(9))) ||
       (equal_nata(c, nat_of_integer(BigInt(10))) ||
         equal_nata(c, nat_of_integer(BigInt(13))))),
    content(l))))
     case RuleLine() =>
       (Some[blockNode[List[nat]]](Thematic[List[nat]]()),
         (ds, tl[List[nat]](src)))
     case Item(_, _, _, _) =>
       parseParagraph(tl[List[nat]](src), t, path, ds,
                       List(dropWhile[nat](((c : nat) =>
     equal_nata(c, nat_of_integer(BigInt(32))) ||
       equal_nata(c, nat_of_integer(BigInt(9))) ||
       (equal_nata(c, nat_of_integer(BigInt(10))) ||
         equal_nata(c, nat_of_integer(BigInt(13))))),
    content(l))))
     case Prose() =>
       parseParagraph(tl[List[nat]](src), t, path, ds,
                       List(dropWhile[nat](((c : nat) =>
     equal_nata(c, nat_of_integer(BigInt(32))) ||
       equal_nata(c, nat_of_integer(BigInt(9))) ||
       (equal_nata(c, nat_of_integer(BigInt(10))) ||
         equal_nata(c, nat_of_integer(BigInt(13))))),
    content(l))))
   })

def suffixI(x0 : scanner) : List[nat] = x0 match {
  case Scan(x1, x2, x3, x4, x5, x6) => x1
}

def pieces(x0 : scanner) : List[piece] = x0 match {
  case Scan(x1, x2, x3, x4, x5, x6) => x3
}

def brackets(x0 : scanner) : List[bracket] = x0 match {
  case Scan(x1, x2, x3, x4, x5, x6) => x5
}

def heightI(x0 : scanner) : nat = x0 match {
  case Scan(x1, x2, x3, x4, x5, x6) => x4
}

def epoch(x0 : scanner) : nat = x0 match {
  case Scan(x1, x2, x3, x4, x5, x6) => x6
}

def mark(x0 : delimiter) : nat = x0 match {
  case Delim(x1, x2, x3, x4) => x1
}

def literalPiece(x0 : piece) : spanNode[address] = x0 match {
  case Node(v) => v
  case Run(d, k) => Plain[address](replicate[nat](k, mark(d)))
}

def closes(x0 : delimiter) : Boolean = x0 match {
  case Delim(x1, x2, x3, x4) => x4
}

def initial(x0 : delimiter) : nat = x0 match {
  case Delim(x1, x2, x3, x4) => x2
}

def opens(x0 : delimiter) : Boolean = x0 match {
  case Delim(x1, x2, x3, x4) => x3
}

def matches(a : delimiter, b : delimiter) : Boolean =
  opens(a) &&
    (closes(b) &&
      (equal_nata(mark(a), mark(b)) &&
        (! (closes(a) || opens(b)) ||
          (! (equal_nata(modulo_nat(plus_nat(initial(a), initial(b)),
                                     nat_of_integer(BigInt(3))),
                          zero_nat)) ||
            equal_nata(modulo_nat(initial(a), nat_of_integer(BigInt(3))),
                        zero_nat) &&
              equal_nata(modulo_nat(initial(b), nat_of_integer(BigInt(3))),
                          zero_nat)))))

def nearest(x0 : List[piece], b : delimiter,
             acc : List[spanNode[address]]) : Option[(delimiter,
               (nat, (List[spanNode[address]], List[piece])))]
  =
  (x0, b, acc) match {
  case (Nil, b, acc) => None
  case (p :: ps, b, acc) =>
    (p match {
       case Node(x) => nearest(ps, b, x :: acc)
       case Run(a, k) =>
         (matches(a, b) match {
           case true => Some[(delimiter,
                               (nat, (List[spanNode[address]],
                                       List[piece])))]((a, (k, (acc, ps))))
           case false => nearest(ps, b, literalPiece(p) :: acc) })
     })
}

def closeRun(n : nat, b : delimiter, k : nat, ps : List[piece]) : List[piece] =
  (equal_nata(n, zero_nat) match { case true => ps
    case false => (nearest(ps, b, Nil) match {
                     case None => Run(b, k) :: ps
                     case Some((a, (j, (body, rest)))) =>
                       {
                         val strong =
                           less_eq_nat(nat_of_integer(BigInt(2)), j) &&
                             less_eq_nat(nat_of_integer(BigInt(2)), k) : Boolean
                         val w =
                           (strong match {
                             case true => nat_of_integer(BigInt(2))
                             case false => one_nat }) : nat
                         val tail =
                           (less_nat(w, j) match {
                             case true => Run(a, minus_nat(j, w)) :: rest
                             case false => rest }) : (List[piece])
                         val reduced =
                           Node(Emphasis[address](strong, body)) ::
                             tail : (List[piece]);
                         (less_nat(w, k) match {
                           case true => closeRun(minus_nat(n, one_nat), b,
          minus_nat(k, w), reduced)
                           case false => reduced })
                       }
                   })
    })

def reduce(ps : List[piece], x1 : piece) : List[piece] = (ps, x1) match {
  case (ps, Node(v)) => Node(v) :: ps
  case (ps, Run(d, k)) =>
    (closes(d) match { case true => closeRun(k, d, k, ps)
      case false => Run(d, k) :: ps })
}

def resolveRuns(ps : List[piece]) : List[spanNode[address]] =
  rev[spanNode[address]](map[piece,
                              spanNode[address]](((a : piece) =>
           literalPiece(a)),
          foldl[List[piece],
                 piece](((a : List[piece]) => (b : piece) => reduce(a, b)), Nil,
                         rev[piece](ps))))

def pushPiece(s : scanner, p : piece, c : nat, ys : List[nat]) : scanner =
  Scan(ys, c, p :: pieces(s), Suc(heightI(s)), brackets(s), epoch(s))

def inlineTarget(t : tables,
                  xs : List[nat]) : Option[((List[nat], List[nat]), List[nat])]
  =
  (! (equal_nata((xs match {
                    case Nil => zero_nat
                    case c :: _ => c
                  }),
                  nat_of_integer(BigInt(40)))) match {
    case true => None
    case false => {
                    val ys = gap(tl[nat](xs)) : (List[nat]);
                    (equal_nata((ys match {
                                   case Nil => zero_nat
                                   case c :: _ => c
                                 }),
                                 nat_of_integer(BigInt(41))) match {
                      case true => Some[((List[nat], List[nat]),
  List[nat])](((Nil, Nil), tl[nat](ys)))
                      case false => linkBody(t, RightParen(), ys) })
                  }
    })

def reference(t : tables, ks : List[List[nat]], raw : List[nat],
               xs : List[nat]) : Option[(address, List[nat])]
  =
  bind[(List[nat], List[nat]),
        (address,
          List[nat])]((label(t, xs) match {
                         case None =>
                           bind[(List[nat], List[nat]),
                                 (List[nat],
                                   List[nat])](label(t, raw),
        ((a : (List[nat], List[nat])) =>
          {
            val (k, tail) = a : ((List[nat], List[nat]));
            bind[Unit,
                  (List[nat],
                    List[nat])](guardP(equal_lista[nat](tail, xs)),
                                 ((_ : Unit) =>
                                   Some[(List[nat],
  List[nat])]((k, (equal_lista[nat](take[nat](size_list[nat](List(nat_of_integer(BigInt(91)),
                           nat_of_integer(BigInt(93)))),
       xs),
                                     List(nat_of_integer(BigInt(91)),
   nat_of_integer(BigInt(93)))) match {
                    case true => drop[nat](nat_of_integer(BigInt(2)), xs)
                    case false => xs })))))
          }))
                         case Some(a) => Some[(List[nat], List[nat])](a)
                       }),
                       ((a : (List[nat], List[nat])) =>
                         {
                           val (key, ys) = a : ((List[nat], List[nat]));
                           bind[Unit,
                                 (address,
                                   List[nat])](guardP(member[List[nat]](ks,
                                 key)),
        ((_ : Unit) => Some[(address, List[nat])]((Indirect(key), ys))))
                         }))

def linkEnd(t : tables, ks : List[List[nat]], raw : List[nat],
             xs : List[nat]) : Option[((address, nat), List[nat])]
  =
  retry[((address, nat),
          List[nat])](map_option[((List[nat], List[nat]), List[nat]),
                                  ((address, nat),
                                    List[nat])](((a : ((List[nat], List[nat]),
                List[nat]))
           =>
          {
            val (d, aa) = a : (((List[nat], List[nat]), List[nat]));
            ((Direct(d), nat_of_integer(BigInt(41))), aa)
          }),
         inlineTarget(t, xs)),
                       ((_ : Unit) =>
                         map_option[(address, List[nat]),
                                     ((address, nat),
                                       List[nat])](((a : (address, List[nat]))
              =>
             {
               val (d, aa) = a : ((address, List[nat]));
               ((d, nat_of_integer(BigInt(93))), aa)
             }),
            reference(t, ks, raw, xs))))

def closeBracket(t : tables, ks : List[List[nat]], s : scanner,
                  xs : List[nat]) : scanner
  =
  (brackets(s) match {
     case Nil =>
       pushPiece(s, Node(Plain[address](List(nat_of_integer(BigInt(93))))),
                  nat_of_integer(BigInt(93)), xs)
     case Bracket(raw, k, img, stamp) :: older =>
       {
         val e = epoch(s) : nat
         val ps = pieces(s) : (List[piece])
         val h = heightI(s) : nat;
         ((img || equal_nata(stamp, e) match {
            case true => linkEnd(t, ks, raw, xs) case false => None })
            match {
            case None =>
              Scan(xs, nat_of_integer(BigInt(93)),
                    Node(Plain[address](List(nat_of_integer(BigInt(93))))) ::
                      ps,
                    Suc(h), older, e)
            case Some(((dest, c), ys)) =>
              {
                val body =
                  resolveRuns(take[piece](minus_nat(minus_nat(h, k), one_nat),
   ps)) : (List[spanNode[address]])
                val v = Link[address](img, dest, body) : (spanNode[address]);
                Scan(ys, c, Node(v) :: drop[piece](minus_nat(h, k), ps), Suc(k),
                      older,
                      (img match { case true => e case false => Suc(e) }))
              }
          })
       }
   })

def openBracket(s : scanner, img : Boolean, xs : List[nat]) : scanner =
  {
    val k = heightI(s) : nat
    val e = epoch(s) : nat
    val b = Bracket(xs, k, img, e) : bracket
    val text =
      (img match {
        case true => List(nat_of_integer(BigInt(33)),
                           nat_of_integer(BigInt(91)))
        case false => List(nat_of_integer(BigInt(91))) }) : (List[nat]);
    Scan(tl[nat](xs), nat_of_integer(BigInt(91)),
          Node(Plain[address](text)) :: pieces(s), Suc(k), b :: brackets(s), e)
  }

def prior(x0 : scanner) : nat = x0 match {
  case Scan(x1, x2, x3, x4, x5, x6) => x2
}

def symbols(x0 : tables) : dictionary = x0 match {
  case Tables(x1, x2, x3, x4) => x2
}

def punctuation(t : tables, c : nat) : Boolean =
  (less_nat(c, nat_of_integer(BigInt(128))) match { case true => punct(c)
    case false => ! (is_none[List[nat]](lookupD(symbols(t), c))) })

def spaces(x0 : tables) : dictionary = x0 match {
  case Tables(x1, x2, x3, x4) => x1
}

def whitespace(t : tables, c : nat) : Boolean =
  (less_nat(c, nat_of_integer(BigInt(128))) match {
    case true => equal_nata(c, nat_of_integer(BigInt(32))) ||
                   equal_nata(c, nat_of_integer(BigInt(9))) ||
                   (equal_nata(c, nat_of_integer(BigInt(10))) ||
                     equal_nata(c, nat_of_integer(BigInt(13)))) ||
                   equal_nata(c, nat_of_integer(BigInt(12)))
    case false => ! (is_none[List[nat]](lookupD(spaces(t), c))) })

def flank(t : tables, a : nat, b : nat) : Boolean =
  ! (whitespace(t, b)) &&
    (! (punctuation(t, b)) || (whitespace(t, a) || punctuation(t, a)))

def classify(t : tables, a : nat, c : nat, b : nat, n : nat) : delimiter =
  {
    val l = flank(t, a, b) : Boolean
    val r = flank(t, b, a) : Boolean;
    Delim(c, n,
           l && (equal_nata(c, nat_of_integer(BigInt(42))) ||
                  (! r || punctuation(t, a))),
           r && (equal_nata(c, nat_of_integer(BigInt(42))) ||
                  (! l || punctuation(t, b))))
  }

def markerStep(t : tables, s : scanner, c : nat, xs : List[nat]) : scanner =
  {
    val w =
      size_list[nat](takeWhile[nat](((a : nat) => equal_nata(c, a)), xs)) : nat
    val ys = drop[nat](w, xs) : (List[nat])
    val d =
      classify(t, prior(s), c,
                (nulla[nat](ys) match { case true => nat_of_integer(BigInt(10))
                  case false => (ys match {
                                   case Nil => zero_nat
                                   case ca :: _ => ca
                                 })
                  }),
                w) : delimiter;
    pushPiece(s, Run(d, w), c, ys)
  }

def spaceStep(s : scanner, xs : List[nat]) : scanner =
  {
    val pad =
      takeWhile[nat](((a : nat) => equal_nata(nat_of_integer(BigInt(32)), a)),
                      xs) : (List[nat])
    val ys = drop[nat](size_list[nat](pad), xs) : (List[nat]);
    (equal_nata((ys match {
                   case Nil => zero_nat
                   case c :: _ => c
                 }),
                 nat_of_integer(BigInt(10))) match {
      case true => pushPiece(s, Node(Break[address](less_eq_nat(nat_of_integer(BigInt(2)),
                         size_list[nat](pad)))),
                              nat_of_integer(BigInt(10)),
                              dropWhile[nat](((c : nat) =>
       equal_nata(c, nat_of_integer(BigInt(32))) ||
         equal_nata(c, nat_of_integer(BigInt(9)))),
      tl[nat](ys)))
      case false => pushPiece(s, Node(Plain[address](pad)),
                               nat_of_integer(BigInt(32)), ys)
      })
  }

def ordinary(c : nat) : Boolean =
  ! (member[nat](List(nat_of_integer(BigInt(92)), nat_of_integer(BigInt(96)),
                       nat_of_integer(BigInt(38)), nat_of_integer(BigInt(60)),
                       nat_of_integer(BigInt(42)), nat_of_integer(BigInt(95)),
                       nat_of_integer(BigInt(33)), nat_of_integer(BigInt(91)),
                       nat_of_integer(BigInt(93)), nat_of_integer(BigInt(10)),
                       nat_of_integer(BigInt(32))),
                  c))

def plainStep(s : scanner, c : nat, cs : List[nat]) : scanner =
  {
    val xs = c :: takeWhile[nat](((a : nat) => ordinary(a)), cs) : (List[nat]);
    pushPiece(s, Node(Plain[address](xs)), last[nat](xs),
               drop[nat](minus_nat(size_list[nat](xs), one_nat), cs))
  }

def scheme(xs : List[nat]) : Boolean =
  {
    val s =
      takeWhile[nat](((c : nat) =>
                       letter(c) || digit(c) ||
                         member[nat](List(nat_of_integer(BigInt(43)),
   nat_of_integer(BigInt(46)), nat_of_integer(BigInt(45))),
                                      c)),
                      xs) : (List[nat]);
    letter((xs match {
              case Nil => zero_nat
              case c :: _ => c
            })) &&
      (less_eq_nat(nat_of_integer(BigInt(2)), size_list[nat](s)) &&
        (less_eq_nat(size_list[nat](s), nat_of_integer(BigInt(32))) &&
          equal_nata((drop[nat](size_list[nat](s), xs) match {
                        case Nil => zero_nat
                        case c :: _ => c
                      }),
                      nat_of_integer(BigInt(58)))))
  }

def dnsLabel(ds : List[nat]) : Boolean =
  (letter((ds match {
             case Nil => zero_nat
             case c :: _ => c
           })) ||
    digit((ds match {
             case Nil => zero_nat
             case c :: _ => c
           }))) &&
    (less_eq_nat(size_list[nat](ds), nat_of_integer(BigInt(63))) &&
      (! (equal_nata(last[nat](ds), nat_of_integer(BigInt(45)))) &&
        list_all[nat](((c : nat) =>
                        letter(c) || digit(c) ||
                          equal_nata(c, nat_of_integer(BigInt(45)))),
                       ds)))

def email(xs : List[nat]) : Boolean =
  {
    val user =
      takeWhile[nat](((c : nat) =>
                       letter(c) || digit(c) ||
                         member[nat](List(nat_of_integer(BigInt(39)),
   nat_of_integer(BigInt(96))) ++
                                       ascii(List(Char(false, true, true, true,
                false, true, false, false),
           Char(true, false, false, false, false, true, false, false),
           Char(true, true, false, false, false, true, false, false),
           Char(false, false, true, false, false, true, false, false),
           Char(true, false, true, false, false, true, false, false),
           Char(false, true, true, false, false, true, false, false),
           Char(false, true, false, true, false, true, false, false),
           Char(true, true, false, true, false, true, false, false),
           Char(true, true, true, true, false, true, false, false),
           Char(true, false, true, true, true, true, false, false),
           Char(true, true, true, true, true, true, false, false),
           Char(false, true, true, true, true, false, true, false),
           Char(true, true, true, true, true, false, true, false),
           Char(true, true, false, true, true, true, true, false),
           Char(false, false, true, true, true, true, true, false),
           Char(true, false, true, true, true, true, true, false),
           Char(false, true, true, true, true, true, true, false),
           Char(true, false, true, true, false, true, false, false))),
                                      c)),
                      xs) : (List[nat])
    val ds = drop[nat](size_list[nat](user), xs) : (List[nat]);
    ! (nulla[nat](user)) &&
      (equal_nata((ds match {
                     case Nil => zero_nat
                     case c :: _ => c
                   }),
                   nat_of_integer(BigInt(64))) &&
        list_all[List[nat]](((a : List[nat]) => dnsLabel(a)),
                             splitGlyphs(tl[nat](ds),
  nat_of_integer(BigInt(46)), Nil, Nil)))
  }

def autoLink(xs : List[nat]) : Option[((List[nat], List[nat]), List[nat])] =
  {
    val body =
      takeWhile[nat](((c : nat) =>
                       less_nat(nat_of_integer(BigInt(32)), c) &&
                         ! (member[nat](List(nat_of_integer(BigInt(60)),
      nat_of_integer(BigInt(62)), nat_of_integer(BigInt(127))),
 c))),
                      xs) : (List[nat])
    val ys = drop[nat](size_list[nat](body), xs) : (List[nat]);
    (! (equal_nata((ys match {
                      case Nil => zero_nat
                      case c :: _ => c
                    }),
                    nat_of_integer(BigInt(62)))) match {
      case true => None
      case false => (scheme(body) match {
                      case true => Some[((List[nat], List[nat]),
  List[nat])](((body, body), tl[nat](ys)))
                      case false => (email(body) match {
                                      case true => Some[((List[nat], List[nat]),
                  List[nat])](((ascii(List(Char(true, false, true, true, false,
         true, true, false),
    Char(true, false, false, false, false, true, true, false),
    Char(true, false, false, true, false, true, true, false),
    Char(false, false, true, true, false, true, true, false),
    Char(false, false, true, false, true, true, true, false),
    Char(true, true, true, true, false, true, true, false),
    Char(false, true, false, true, true, true, false, false))) ++
                                  body,
                                 body),
                                tl[nat](ys)))
                                      case false => None })
                      })
      })
  }

def htmlP : pattern =
  EitherP(openTag,
           EitherP(closeTag,
                    EitherP(ThenP(Lit(ascii(List(Char(false, false, true, true,
               true, true, false, false),
          Char(true, false, false, false, false, true, false, false),
          Char(true, false, true, true, false, true, false, false),
          Char(true, false, true, true, false, true, false, false)))),
                                   EitherP(Lit(List(nat_of_integer(BigInt(62)))),
    EitherP(Lit(ascii(List(Char(true, false, true, true, false, true, false,
                                 false),
                            Char(false, true, true, true, true, true, false,
                                  false)))),
             Through(ascii(List(Char(true, false, true, true, false, true,
                                      false, false),
                                 Char(true, false, true, true, false, true,
                                       false, false),
                                 Char(false, true, true, true, true, true,
                                       false, false))))))),
                             EitherP(ThenP(Lit(ascii(List(Char(false, false,
                        true, true, true, true, false, false),
                   Char(true, true, true, true, true, true, false, false)))),
    Through(ascii(List(Char(true, true, true, true, true, true, false, false),
                        Char(false, true, true, true, true, true, false,
                              false))))),
                                      EitherP(ThenP(Lit(ascii(List(Char(false,
                                 false, true, true, true, true, false, false),
                            Char(true, false, false, false, false, true, false,
                                  false)))),
             ThenP(Test(Alpha()), Through(List(nat_of_integer(BigInt(62)))))),
       ThenP(Lit(ascii(List(Char(false, false, true, true, true, true, false,
                                  false),
                             Char(true, false, false, false, false, true, false,
                                   false),
                             Char(true, true, false, true, true, false, true,
                                   false),
                             Char(true, true, false, false, false, false, true,
                                   false),
                             Char(false, false, true, false, false, false, true,
                                   false),
                             Char(true, false, false, false, false, false, true,
                                   false),
                             Char(false, false, true, false, true, false, true,
                                   false),
                             Char(true, false, false, false, false, false, true,
                                   false),
                             Char(true, true, false, true, true, false, true,
                                   false)))),
              Through(ascii(List(Char(true, false, true, true, true, false,
                                       true, false),
                                  Char(true, false, true, true, true, false,
true, false),
                                  Char(false, true, true, true, true, true,
false, false))))))))))

def angleStep(s : scanner, cs : List[nat]) : scanner =
  (autoLink(cs) match {
     case None =>
       (readP(htmlP, nat_of_integer(BigInt(60)) :: cs) match {
          case None => plainStep(s, nat_of_integer(BigInt(60)), cs)
          case Some(ys) =>
            pushPiece(s, Node(InlineHTML[address](take[nat](minus_nat(Suc(size_list[nat](cs)),
                               size_list[nat](ys)),
                     nat_of_integer(BigInt(60)) :: cs))),
                       nat_of_integer(BigInt(62)), ys)
        })
     case Some(((url, body), ys)) =>
       pushPiece(s, Node(Link[address](false, Direct((url, Nil)),
List(Plain[address](body)))),
                  nat_of_integer(BigInt(62)), ys)
   })

def seekTicks(x0 : List[nat], w : nat, k : nat,
               acc : List[nat]) : Option[(List[nat], List[nat])]
  =
  (x0, w, k, acc) match {
  case (Nil, w, k, acc) =>
    (equal_nata(k, w) match {
      case true => Some[(List[nat],
                          List[nat])]((rev[nat](drop[nat](k, acc)), Nil))
      case false => None })
  case (c :: cs, w, k, acc) =>
    (equal_nata(c, nat_of_integer(BigInt(96))) match {
      case true => seekTicks(cs, w, plus_nat(k, one_nat), c :: acc)
      case false => (equal_nata(k, w) match {
                      case true => Some[(List[nat],
  List[nat])]((rev[nat](drop[nat](k, acc)), c :: cs))
                      case false => seekTicks(cs, w, zero_nat,
       (equal_nata(c, nat_of_integer(BigInt(10))) match {
         case true => nat_of_integer(BigInt(32)) case false => c }) ::
         acc)
                      })
      })
}

def butlast[A](xs : List[A]) : List[A] = rev[A](tl[A](rev[A](xs)))

def padCode(xs : List[nat]) : List[nat] =
  (equal_nata((xs match {
                 case Nil => zero_nat
                 case c :: _ => c
               }),
               nat_of_integer(BigInt(32))) &&
     (equal_nata(last[nat](xs), nat_of_integer(BigInt(32))) &&
       list_ex[nat](((c : nat) =>
                      ! (equal_nata(c, nat_of_integer(BigInt(32))))),
                     xs)) match {
    case true => butlast[nat](tl[nat](xs)) case false => xs })

def codeStep(s : scanner, xs : List[nat]) : scanner =
  {
    val ticks =
      takeWhile[nat](((a : nat) => equal_nata(nat_of_integer(BigInt(96)), a)),
                      xs) : (List[nat])
    val w = size_list[nat](ticks) : nat
    val rest = drop[nat](w, xs) : (List[nat]);
    (seekTicks(rest, w, zero_nat, Nil) match {
       case None =>
         pushPiece(s, Node(Plain[address](ticks)), nat_of_integer(BigInt(96)),
                    rest)
       case Some((body, a)) =>
         pushPiece(s, Node(InlineCode[address](padCode(body))),
                    nat_of_integer(BigInt(96)), a)
     })
  }

def nextInline(t : tables, ks : List[List[nat]], s : scanner, c : nat,
                cs : List[nat]) : scanner
  =
  (equal_nata(c, nat_of_integer(BigInt(92))) &&
     equal_nata((cs match {
                   case Nil => zero_nat
                   case ca :: _ => ca
                 }),
                 nat_of_integer(BigInt(10))) match {
    case true => pushPiece(s, Node(Break[address](true)),
                            nat_of_integer(BigInt(10)),
                            dropWhile[nat](((ca : nat) =>
     equal_nata(ca, nat_of_integer(BigInt(32))) ||
       equal_nata(ca, nat_of_integer(BigInt(9)))),
    tl[nat](cs)))
    case false => (equal_nata(c, nat_of_integer(BigInt(92))) &&
                     punct((cs match {
                              case Nil => zero_nat
                              case ca :: _ => ca
                            })) match {
                    case true => pushPiece(s,
    Node(Plain[address](List((cs match {
                                case Nil => zero_nat
                                case ca :: _ => ca
                              })))),
    (cs match {
       case Nil => zero_nat
       case ca :: _ => ca
     }),
    tl[nat](cs))
                    case false => (equal_nata(c,
       nat_of_integer(BigInt(38))) match {
                                    case true => (entity(t, cs) match {
            case None => plainStep(s, c, cs)
            case Some((v, a)) =>
              pushPiece(s, Node(Plain[address](v)), nat_of_integer(BigInt(59)),
                         a)
          })
                                    case false => (equal_nata(c,
                       nat_of_integer(BigInt(96))) match {
            case true => codeStep(s, c :: cs)
            case false => (equal_nata(c, nat_of_integer(BigInt(60))) match {
                            case true => angleStep(s, cs)
                            case false => (equal_nata(c,
               nat_of_integer(BigInt(42))) ||
     equal_nata(c, nat_of_integer(BigInt(95))) match {
    case true => markerStep(t, s, c, c :: cs)
    case false => (equal_nata(c, nat_of_integer(BigInt(33))) &&
                     equal_nata((cs match {
                                   case Nil => zero_nat
                                   case ca :: _ => ca
                                 }),
                                 nat_of_integer(BigInt(91))) match {
                    case true => openBracket(s, true, cs)
                    case false => (equal_nata(c,
       nat_of_integer(BigInt(91))) match {
                                    case true => openBracket(s, false, c :: cs)
                                    case false => (equal_nata(c,
                       nat_of_integer(BigInt(93))) match {
            case true => closeBracket(t, ks, s, cs)
            case false => (equal_nata(c, nat_of_integer(BigInt(10))) ||
                             equal_nata(c, nat_of_integer(BigInt(32))) match {
                            case true => spaceStep(s, c :: cs)
                            case false => plainStep(s, c, cs) })
            })
                                    })
                    })
    })
                            })
            })
                                    })
                    })
    })

def scan(n : nat, t : tables, ks : List[List[nat]], s : scanner) : List[piece] =
  (equal_nata(n, zero_nat) match { case true => pieces(s)
    case false => (suffixI(s) match {
                     case Nil => pieces(s)
                     case c :: cs =>
                       scan(minus_nat(n, one_nat), t, ks,
                             nextInline(t, ks, s, c, cs))
                   })
    })

def hd[A](x0 : List[A]) : A = x0 match {
  case x21 :: x22 => x21
}

def blankB(s : siblings) : siblings =
  Siblings(doneB(s), pendingB(s), seenB(s), separated(s), seenB(s))

def hex(n : nat) : nat =
  (less_nat(n, nat_of_integer(BigInt(10))) match {
    case true => plus_nat(n, nat_of_integer(BigInt(48)))
    case false => plus_nat(n, nat_of_integer(BigInt(55))) })

def escapeChar(c : nat) : List[nat] =
  (equal_nata(c, nat_of_integer(BigInt(38))) match {
    case true => ascii(List(Char(false, true, true, false, false, true, false,
                                  false),
                             Char(true, false, false, false, false, true, true,
                                   false),
                             Char(true, false, true, true, false, true, true,
                                   false),
                             Char(false, false, false, false, true, true, true,
                                   false),
                             Char(true, true, false, true, true, true, false,
                                   false)))
    case false => (equal_nata(c, nat_of_integer(BigInt(60))) match {
                    case true => ascii(List(Char(false, true, true, false,
          false, true, false, false),
     Char(false, false, true, true, false, true, true, false),
     Char(false, false, true, false, true, true, true, false),
     Char(true, true, false, true, true, true, false, false)))
                    case false => (equal_nata(c,
       nat_of_integer(BigInt(62))) match {
                                    case true => ascii(List(Char(false, true,
                          true, false, false, true, false, false),
                     Char(true, true, true, false, false, true, true, false),
                     Char(false, false, true, false, true, true, true, false),
                     Char(true, true, false, true, true, true, false, false)))
                                    case false => (equal_nata(c,
                       nat_of_integer(BigInt(34))) match {
            case true => ascii(List(Char(false, true, true, false, false, true,
  false, false),
                                     Char(true, false, false, false, true, true,
   true, false),
                                     Char(true, false, true, false, true, true,
   true, false),
                                     Char(true, true, true, true, false, true,
   true, false),
                                     Char(false, false, true, false, true, true,
   true, false),
                                     Char(true, true, false, true, true, true,
   false, false)))
            case false => List(c) })
                                    })
                    })
    })

def escapeHTML(xs : List[nat]) : List[nat] =
  maps[nat, nat](((a : nat) => escapeChar(a)), xs)

def fst[A, B](x0 : (A, B)) : A = x0 match {
  case (x1, x2) => x1
}

def divide_integer(k : BigInt, l : BigInt) : BigInt =
  fst[BigInt, BigInt](divmod_integer(k, l))

def divide_nat(m : nat, n : nat) : nat =
  Nat(divide_integer(integer_of_nat(m), integer_of_nat(n)))

def percent(c : nat) : List[nat] =
  (letter(c) || digit(c) ||
     (equal_nata(c, nat_of_integer(BigInt(39))) ||
       member[nat](ascii(List(Char(true, false, true, true, false, true, false,
                                    false),
                               Char(true, true, true, true, true, false, true,
                                     false),
                               Char(false, true, true, true, false, true, false,
                                     false),
                               Char(true, false, false, false, false, true,
                                     false, false),
                               Char(false, true, true, true, true, true, true,
                                     false),
                               Char(false, true, false, true, false, true,
                                     false, false),
                               Char(false, false, false, true, false, true,
                                     false, false),
                               Char(true, false, false, true, false, true,
                                     false, false),
                               Char(true, true, false, true, true, true, false,
                                     false),
                               Char(false, false, true, true, false, true,
                                     false, false),
                               Char(true, true, true, true, false, true, false,
                                     false),
                               Char(true, true, true, true, true, true, false,
                                     false),
                               Char(false, true, false, true, true, true, false,
                                     false),
                               Char(false, false, false, false, false, false,
                                     true, false),
                               Char(false, true, true, false, false, true,
                                     false, false),
                               Char(true, false, true, true, true, true, false,
                                     false),
                               Char(true, true, false, true, false, true, false,
                                     false),
                               Char(false, false, true, false, false, true,
                                     false, false),
                               Char(true, true, false, false, false, true,
                                     false, false),
                               Char(true, false, true, false, false, true,
                                     false, false))),
                    c)) match {
    case true => List(c)
    case false => List(nat_of_integer(BigInt(37)),
                        hex(divide_nat(c, nat_of_integer(BigInt(16)))),
                        hex(modulo_nat(c, nat_of_integer(BigInt(16)))))
    })

def utf(n : nat) : List[nat] =
  (less_nat(n, nat_of_integer(BigInt(128))) match { case true => List(n)
    case false => (less_nat(n, nat_of_integer(BigInt(2048))) match {
                    case true => List(plus_nat(nat_of_integer(BigInt(192)),
        divide_nat(n, nat_of_integer(BigInt(64)))),
                                       plus_nat(nat_of_integer(BigInt(128)),
         modulo_nat(n, nat_of_integer(BigInt(64)))))
                    case false => (less_nat(n,
     nat_of_integer(BigInt(65536))) match {
                                    case true => List(plus_nat(nat_of_integer(BigInt(224)),
                        divide_nat(n, nat_of_integer(BigInt(4096)))),
               plus_nat(nat_of_integer(BigInt(128)),
                         modulo_nat(divide_nat(n, nat_of_integer(BigInt(64))),
                                     nat_of_integer(BigInt(64)))),
               plus_nat(nat_of_integer(BigInt(128)),
                         modulo_nat(n, nat_of_integer(BigInt(64)))))
                                    case false => List(plus_nat(nat_of_integer(BigInt(240)),
                         divide_nat(n, nat_of_integer(BigInt(262144)))),
                plus_nat(nat_of_integer(BigInt(128)),
                          modulo_nat(divide_nat(n,
         nat_of_integer(BigInt(4096))),
                                      nat_of_integer(BigInt(64)))),
                plus_nat(nat_of_integer(BigInt(128)),
                          modulo_nat(divide_nat(n, nat_of_integer(BigInt(64))),
                                      nat_of_integer(BigInt(64)))),
                plus_nat(nat_of_integer(BigInt(128)),
                          modulo_nat(n, nat_of_integer(BigInt(64)))))
                                    })
                    })
    })

def uri(xs : List[nat]) : List[nat] =
  escapeHTML(maps[nat, nat](((a : nat) => percent(a)),
                             maps[nat, nat](((a : nat) => utf(a)), xs)))

def addItem(s : siblings, d : nat, start : Option[nat],
             child : siblings) : siblings
  =
  {
    val bs =
      rev[blockNode[List[nat]]](flushB(child)) : (List[blockNode[List[nat]]])
    val tight = ! (separated(child)) : Boolean
    val fresh =
      Siblings(flushB(s), Some[batch](Batch(d, start, tight, List(bs))), true,
                separatedB(s), gapB(child)) : siblings;
    (pendingB(s) match {
       case None => fresh
       case Some(Batch(c, k, old, items)) =>
         (! (equal_nata(c, d)) match { case true => fresh
           case false => Siblings(doneB(s),
                                   Some[batch](Batch(d, k,
              old && (! (gapB(s)) && tight), bs :: items)),
                                   true, separated(s), gapB(child))
           })
     })
  }

def attr(name : List[char], xs : List[nat]) : List[nat] =
  List(nat_of_integer(BigInt(32))) ++
    (ascii(name) ++
      (List(nat_of_integer(BigInt(61)), nat_of_integer(BigInt(34))) ++
        (xs ++ List(nat_of_integer(BigInt(34))))))

def wrap(tag : List[nat], attrs : List[nat], body : List[nat]) : List[nat] =
  List(nat_of_integer(BigInt(60))) ++
    (tag ++
      (attrs ++
        (List(nat_of_integer(BigInt(62))) ++
          (body ++
            (List(nat_of_integer(BigInt(60)), nat_of_integer(BigInt(47))) ++
              (tag ++ List(nat_of_integer(BigInt(62)))))))))

def map_blockNode[A, B](f : A => B, x1 : blockNode[A]) : blockNode[B] = (f, x1)
  match {
  case (f, Paragraph(x1)) => Paragraph[B](f(x1))
  case (f, Header(x21, x22)) => Header[B](x21, f(x22))
  case (f, Thematic()) => Thematic[B]()
  case (f, CodeBlock(x41, x42)) => CodeBlock[B](x41, x42)
  case (f, RawBlock(x5)) => RawBlock[B](x5)
  case (f, Quote(x6)) =>
    Quote[B](map[blockNode[A],
                  blockNode[B]](((a : blockNode[A]) =>
                                  map_blockNode[A, B](f, a)),
                                 x6))
  case (f, Listing(x71, x72, x73)) =>
    Listing[B](x71, x72,
                map[List[blockNode[A]],
                     List[blockNode[B]]](((a : List[blockNode[A]]) =>
   map[blockNode[A],
        blockNode[B]](((aa : blockNode[A]) => map_blockNode[A, B](f, aa)), a)),
  x73))
}

def map_spanNode[A, B](f : A => B, x1 : spanNode[A]) : spanNode[B] = (f, x1)
  match {
  case (f, Plain(x1)) => Plain[B](x1)
  case (f, InlineCode(x2)) => InlineCode[B](x2)
  case (f, InlineHTML(x3)) => InlineHTML[B](x3)
  case (f, Break(x4)) => Break[B](x4)
  case (f, Emphasis(x51, x52)) =>
    Emphasis[B](x51, map[spanNode[A],
                          spanNode[B]](((a : spanNode[A]) =>
 map_spanNode[A, B](f, a)),
x52))
  case (f, Link(x61, x62, x63)) =>
    Link[B](x61, f(x62),
             map[spanNode[A],
                  spanNode[B]](((a : spanNode[A]) => map_spanNode[A, B](f, a)),
                                x63))
}

def addressOf(ds : List[(List[nat], (List[nat], List[nat]))],
               x1 : address) : (List[nat], List[nat])
  =
  (ds, x1) match {
  case (ds, Direct(d)) => d
  case (ds, Indirect(key)) =>
    (map_of[List[nat], (List[nat], List[nat])](ds, key) match {
       case None => (Nil, Nil)
       case Some(a) => id[(List[nat], List[nat])].apply(a)
     })
}

def resolveRefs(doc : (List[(List[nat], (List[nat], List[nat]))],
                        List[blockNode[List[spanNode[address]]]])) : List[blockNode[List[spanNode[(List[nat],
                    List[nat])]]]]
  =
  map[blockNode[List[spanNode[address]]],
       blockNode[List[spanNode[(List[nat],
                                 List[nat])]]]](((a : blockNode[List[spanNode[address]]])
           =>
          map_blockNode[List[spanNode[address]],
                         List[spanNode[(List[nat],
 List[nat])]]](((aa : List[spanNode[address]]) =>
                 map[spanNode[address],
                      spanNode[(List[nat],
                                 List[nat])]](((ab : spanNode[address]) =>
        map_spanNode[address,
                      (List[nat],
                        List[nat])](((ac : address) =>
                                      addressOf(fst[List[(List[nat],
                   (List[nat], List[nat]))],
             List[blockNode[List[spanNode[address]]]]](doc),
         ac)),
                                     ab)),
       aa)),
                a)),
         snd[List[(List[nat], (List[nat], List[nat]))],
              List[blockNode[List[spanNode[address]]]]](doc))

def childrenHTML(fs : List[Boolean => List[nat]], mode : Boolean) : List[nat] =
  maps[Boolean => List[nat], nat](((f : Boolean => List[nat]) => f(mode)), fs)

def languageAttr(info : List[nat]) : List[nat] =
  {
    val lang =
      takeWhile[nat](((c : nat) =>
                       ! (equal_nata(c, nat_of_integer(BigInt(32))) ||
                            equal_nata(c, nat_of_integer(BigInt(9))) ||
                           (equal_nata(c, nat_of_integer(BigInt(10))) ||
                             equal_nata(c, nat_of_integer(BigInt(13)))))),
                      info) : (List[nat])
    val pre =
      ascii(List(Char(false, false, true, true, false, true, true, false),
                  Char(true, false, false, false, false, true, true, false),
                  Char(false, true, true, true, false, true, true, false),
                  Char(true, true, true, false, false, true, true, false),
                  Char(true, false, true, false, true, true, true, false),
                  Char(true, false, false, false, false, true, true, false),
                  Char(true, true, true, false, false, true, true, false),
                  Char(true, false, true, false, false, true, true, false),
                  Char(true, false, true, true, false, true, false,
                        false))) : (List[nat]);
    (nulla[nat](lang) match { case true => Nil
      case false => attr(List(Char(true, true, false, false, false, true, true,
                                    false),
                               Char(false, false, true, true, false, true, true,
                                     false),
                               Char(true, false, false, false, false, true,
                                     true, false),
                               Char(true, true, false, false, true, true, true,
                                     false),
                               Char(true, true, false, false, true, true, true,
                                     false)),
                          escapeHTML((equal_lista[nat](take[nat](size_list[nat](pre),
                          lang),
                pre) match {
                                       case true => lang
                                       case false => pre ++ lang })))
      })
  }

def isPara(x0 : blockNode[List[spanNode[(List[nat], List[nat])]]]) : Boolean =
  x0 match {
  case Paragraph(uu) => true
  case Header(v, va) => false
  case Thematic() => false
  case CodeBlock(v, va) => false
  case RawBlock(v) => false
  case Quote(v) => false
  case Listing(v, va, vb) => false
}

def itemHTML(tight : Boolean,
              bs : List[blockNode[List[spanNode[(List[nat], List[nat])]]]],
              fs : List[Boolean => List[nat]]) : List[nat]
  =
  {
    val body = childrenHTML(fs, tight) : (List[nat])
    val pre =
      (nulla[blockNode[List[spanNode[(List[nat], List[nat])]]]](bs) ||
         tight &&
           isPara(hd[blockNode[List[spanNode[(List[nat],
       List[nat])]]]](bs)) match {
        case true => Nil case false => List(nat_of_integer(BigInt(10)))
        }) : (List[nat])
    val txt =
      (! (nulla[blockNode[List[spanNode[(List[nat], List[nat])]]]](bs)) &&
         (tight &&
           isPara(last[blockNode[List[spanNode[(List[nat],
         List[nat])]]]](bs))) match {
        case true => butlast[nat](body) case false => body }) : (List[nat]);
    wrap(ascii(List(Char(false, false, true, true, false, true, true, false),
                     Char(true, false, false, true, false, true, true, false))),
          Nil, pre ++ txt) ++
      List(nat_of_integer(BigInt(10)))
  }

def decimal(k : nat, n : nat) : List[nat] =
  (equal_nata(k, zero_nat) match { case true => Nil
    case false => (less_nat(n, nat_of_integer(BigInt(10))) match {
                    case true => List(plus_nat(nat_of_integer(BigInt(48)), n))
                    case false => decimal(minus_nat(k, one_nat),
   divide_nat(n, nat_of_integer(BigInt(10)))) ++
                                    List(plus_nat(nat_of_integer(BigInt(48)),
           modulo_nat(n, nat_of_integer(BigInt(10)))))
                    })
    })

def listingHTML(start : Option[nat], tight : Boolean,
                 items : List[List[blockNode[List[spanNode[(List[nat],
                     List[nat])]]]]],
                 fs : List[List[Boolean => List[nat]]]) : List[nat]
  =
  {
    val tag =
      (is_none[nat](start) match {
        case true => ascii(List(Char(true, false, true, false, true, true, true,
                                      false),
                                 Char(false, false, true, true, false, true,
                                       true, false)))
        case false => ascii(List(Char(true, true, true, true, false, true, true,
                                       false),
                                  Char(false, false, true, true, false, true,
true, false)))
        }) : (List[nat])
    val attrs =
      (start match {
         case None => Nil
         case Some(n) =>
           (equal_nata(n, one_nat) match { case true => Nil
             case false => attr(List(Char(true, true, false, false, true, true,
   true, false),
                                      Char(false, false, true, false, true,
    true, true, false),
                                      Char(true, false, false, false, false,
    true, true, false),
                                      Char(false, true, false, false, true,
    true, true, false),
                                      Char(false, false, true, false, true,
    true, true, false)),
                                 decimal(nat_of_integer(BigInt(9)), n))
             })
       }) : (List[nat])
    val body =
      maps[(List[blockNode[List[spanNode[(List[nat], List[nat])]]]],
             List[Boolean => List[nat]]),
            nat](((a : (List[blockNode[List[spanNode[(List[nat], List[nat])]]]],
                         List[Boolean => List[nat]]))
                    =>
                   {
                     val (aa, b) =
                       a : ((List[blockNode[List[spanNode[(List[nat],
                    List[nat])]]]],
                             List[Boolean => List[nat]]));
                     itemHTML(tight, aa, b)
                   }),
                  zip[List[blockNode[List[spanNode[(List[nat], List[nat])]]]],
                       List[Boolean => List[nat]]](items, fs)) : (List[nat]);
    wrap(tag, attrs, nat_of_integer(BigInt(10)) :: body) ++
      List(nat_of_integer(BigInt(10)))
  }

def titleAttr(xs : List[nat]) : List[nat] =
  (nulla[nat](xs) match { case true => Nil
    case false => attr(List(Char(false, false, true, false, true, true, true,
                                  false),
                             Char(true, false, false, true, false, true, true,
                                   false),
                             Char(false, false, true, false, true, true, true,
                                   false),
                             Char(false, false, true, true, false, true, true,
                                   false),
                             Char(true, false, true, false, false, true, true,
                                   false)),
                        escapeHTML(xs))
    })

def spanHTML(x0 : spanNode[(List[nat], List[nat])], alt : Boolean) : List[nat] =
  (x0, alt) match {
  case (Plain(xs), alt) => escapeHTML(xs)
  case (InlineCode(xs), alt) =>
    (alt match { case true => escapeHTML(xs)
      case false => wrap(ascii(List(Char(true, true, false, false, false, true,
  true, false),
                                     Char(true, true, true, true, false, true,
   true, false),
                                     Char(false, false, true, false, false,
   true, true, false),
                                     Char(true, false, true, false, false, true,
   true, false))),
                          Nil, escapeHTML(xs))
      })
  case (InlineHTML(xs), alt) =>
    (alt match { case true => escapeHTML(xs) case false => xs })
  case (Break(hard), alt) =>
    (hard && ! alt match {
      case true => ascii(List(Char(false, false, true, true, true, true, false,
                                    false),
                               Char(false, true, false, false, false, true,
                                     true, false),
                               Char(false, true, false, false, true, true, true,
                                     false),
                               Char(false, false, false, false, false, true,
                                     false, false),
                               Char(true, true, true, true, false, true, false,
                                     false),
                               Char(false, true, true, true, true, true, false,
                                     false))) ++
                     List(nat_of_integer(BigInt(10)))
      case false => List(nat_of_integer(BigInt(10))) })
  case (Emphasis(strong, xs), alt) =>
    {
      val body =
        childrenHTML(map[spanNode[(List[nat], List[nat])],
                          Boolean =>
                            List[nat]](((a : spanNode[(List[nat], List[nat])])
  =>
 (b : Boolean) => spanHTML(a, b)),
xs),
                      alt) : (List[nat]);
      (alt match { case true => body
        case false => wrap((strong match {
                             case true => ascii(List(Char(true, true, false,
                   false, true, true, true, false),
              Char(false, false, true, false, true, true, true, false),
              Char(false, true, false, false, true, true, true, false),
              Char(true, true, true, true, false, true, true, false),
              Char(false, true, true, true, false, true, true, false),
              Char(true, true, true, false, false, true, true, false)))
                             case false => ascii(List(Char(true, false, true,
                    false, false, true, true, false),
               Char(true, false, true, true, false, true, true, false)))
                             }),
                            Nil, body)
        })
    }
  case (Link(img, dest, xs), alt) =>
    {
      val body =
        childrenHTML(map[spanNode[(List[nat], List[nat])],
                          Boolean =>
                            List[nat]](((a : spanNode[(List[nat], List[nat])])
  =>
 (b : Boolean) => spanHTML(a, b)),
xs),
                      alt || img) : (List[nat])
      val url = uri(fst[List[nat], List[nat]](dest)) : (List[nat])
      val title = titleAttr(snd[List[nat], List[nat]](dest)) : (List[nat]);
      (alt match { case true => body
        case false => (img match {
                        case true => ascii(List(Char(false, false, true, true,
              true, true, false, false),
         Char(true, false, false, true, false, true, true, false),
         Char(true, false, true, true, false, true, true, false),
         Char(true, true, true, false, false, true, true, false))) ++
                                       (attr(List(Char(true, true, false, false,
                true, true, true, false),
           Char(false, true, false, false, true, true, true, false),
           Char(true, true, false, false, false, true, true, false)),
      url) ++
 (attr(List(Char(true, false, false, false, false, true, true, false),
             Char(false, false, true, true, false, true, true, false),
             Char(false, false, true, false, true, true, true, false)),
        body) ++
   (title ++
     ascii(List(Char(false, false, false, false, false, true, false, false),
                 Char(true, true, true, true, false, true, false, false),
                 Char(false, true, true, true, true, true, false, false))))))
                        case false => wrap(List(nat_of_integer(BigInt(97))),
    attr(List(Char(false, false, false, true, false, true, true, false),
               Char(false, true, false, false, true, true, true, false),
               Char(true, false, true, false, false, true, true, false),
               Char(false, true, true, false, false, true, true, false)),
          url) ++
      title,
    body)
                        })
        })
    }
}

def spansHTML(xs : List[spanNode[(List[nat], List[nat])]]) : List[nat] =
  childrenHTML(map[spanNode[(List[nat], List[nat])],
                    Boolean =>
                      List[nat]](((a : spanNode[(List[nat], List[nat])]) =>
                                   (b : Boolean) => spanHTML(a, b)),
                                  xs),
                false)

def blockHTML(x0 : blockNode[List[spanNode[(List[nat], List[nat])]]],
               tight : Boolean) : List[nat]
  =
  (x0, tight) match {
  case (Paragraph(xs), tight) =>
    (tight match { case true => spansHTML(xs)
      case false => wrap(List(nat_of_integer(BigInt(112))), Nil, spansHTML(xs))
      }) ++
      List(nat_of_integer(BigInt(10)))
  case (Header(k, xs), tight) =>
    wrap(nat_of_integer(BigInt(104)) :: decimal(one_nat, k), Nil,
          spansHTML(xs)) ++
      List(nat_of_integer(BigInt(10)))
  case (Thematic(), tight) =>
    ascii(List(Char(false, false, true, true, true, true, false, false),
                Char(false, false, false, true, false, true, true, false),
                Char(false, true, false, false, true, true, true, false),
                Char(false, false, false, false, false, true, false, false),
                Char(true, true, true, true, false, true, false, false),
                Char(false, true, true, true, true, true, false, false))) ++
      List(nat_of_integer(BigInt(10)))
  case (CodeBlock(info, body), tight) =>
    wrap(ascii(List(Char(false, false, false, false, true, true, true, false),
                     Char(false, true, false, false, true, true, true, false),
                     Char(true, false, true, false, false, true, true, false))),
          Nil,
          wrap(ascii(List(Char(true, true, false, false, false, true, true,
                                false),
                           Char(true, true, true, true, false, true, true,
                                 false),
                           Char(false, false, true, false, false, true, true,
                                 false),
                           Char(true, false, true, false, false, true, true,
                                 false))),
                languageAttr(info), escapeHTML(body))) ++
      List(nat_of_integer(BigInt(10)))
  case (RawBlock(xs), tight) => xs
  case (Quote(bs), tight) =>
    wrap(ascii(List(Char(false, true, false, false, false, true, true, false),
                     Char(false, false, true, true, false, true, true, false),
                     Char(true, true, true, true, false, true, true, false),
                     Char(true, true, false, false, false, true, true, false),
                     Char(true, true, false, true, false, true, true, false),
                     Char(true, false, false, false, true, true, true, false),
                     Char(true, false, true, false, true, true, true, false),
                     Char(true, true, true, true, false, true, true, false),
                     Char(false, false, true, false, true, true, true, false),
                     Char(true, false, true, false, false, true, true, false))),
          Nil,
          nat_of_integer(BigInt(10)) ::
            childrenHTML(map[blockNode[List[spanNode[(List[nat], List[nat])]]],
                              Boolean =>
                                List[nat]](((a : blockNode[List[spanNode[(List[nat],
                                   List[nat])]]])
      =>
     (b : Boolean) => blockHTML(a, b)),
    bs),
                          false)) ++
      List(nat_of_integer(BigInt(10)))
  case (Listing(start, t, items), tight) =>
    listingHTML(start, t, items,
                 map[List[blockNode[List[spanNode[(List[nat], List[nat])]]]],
                      List[Boolean =>
                             List[nat]]](((a : List[blockNode[List[spanNode[(List[nat],
                                      List[nat])]]]])
    =>
   map[blockNode[List[spanNode[(List[nat], List[nat])]]],
        Boolean =>
          List[nat]](((aa : blockNode[List[spanNode[(List[nat], List[nat])]]])
                        =>
                       (b : Boolean) => blockHTML(aa, b)),
                      a)),
  items))
}

def render(bs : List[blockNode[List[spanNode[(List[nat],
       List[nat])]]]]) : List[nat]
  =
  childrenHTML(map[blockNode[List[spanNode[(List[nat], List[nat])]]],
                    Boolean =>
                      List[nat]](((a : blockNode[List[spanNode[(List[nat],
                         List[nat])]]])
                                    =>
                                   (b : Boolean) => blockHTML(a, b)),
                                  bs),
                false)

def inlines(t : tables, ks : List[List[nat]],
             xs : List[nat]) : List[spanNode[address]]
  =
  resolveRuns(scan(size_list[nat](xs), t, ks,
                    Scan(xs, nat_of_integer(BigInt(10)), Nil, zero_nat, Nil,
                          zero_nat)))

def buildTree(t : tables, ks : List[List[nat]],
               b : blockNode[List[nat]]) : blockNode[List[spanNode[address]]]
  =
  map_blockNode[List[nat],
                 List[spanNode[address]]](((a : List[nat]) =>
    inlines(t, ks, a)),
   b)

def sequenceB(n : nat, t : tables, path : List[frame], firstLine : Option[line],
               emptyItem : Boolean, cur : cursorB) : cursorB
  =
  (equal_nata(n, zero_nat) match { case true => cur
    case false => {
                    val (Cursor(s, ds, src)) = cur : cursorB;
                    (src match {
                       case Nil => cur
                       case x :: xs =>
                         {
                           val (l, present) =
                             (firstLine match {
                                case None => view(path, Line(zero_nat, x))
                                case Some(p) => (p, true)
                              }) : ((line, Boolean));
                           (! present match { case true => cur
                             case false => (openLine(t, false, true, l) match {
      case BlankLine() =>
        (emptyItem && is_none[line](firstLine) match { case true => cur
          case false => sequenceB(minus_nat(n, one_nat), t, path, None,
                                   emptyItem, Cursor(blankB(s), ds, xs))
          })
      case Literal(literal) =>
        {
          val (v, (env, rest)) =
            leaf(t, path, Literal(literal), l, ds,
                  src) : ((Option[blockNode[List[nat]]],
                           (List[(List[nat], (List[nat], List[nat]))],
                             List[List[nat]])));
          sequenceB(minus_nat(n, one_nat), t, path, None, false,
                     Cursor(addB(s, v), env, rest))
        }
      case Quoted(q) =>
        {
          val (Cursor(child, env, rest)) =
            sequenceB(minus_nat(n, one_nat), t, path ++ List(QuoteFrame()),
                       Some[line](q), false,
                       Cursor(Siblings(Nil, None, false, false, false), ds,
                               src)) : cursorB;
          sequenceB(minus_nat(n, one_nat), t, path, None, false,
                     Cursor(addB(s, Some[blockNode[List[nat]]](Quote[List[nat]](rev[blockNode[List[nat]]](flushB(child))))),
                             env, rest))
        }
      case Heading(nat, list) =>
        {
          val (v, (env, rest)) =
            leaf(t, path, Heading(nat, list), l, ds,
                  src) : ((Option[blockNode[List[nat]]],
                           (List[(List[nat], (List[nat], List[nat]))],
                             List[List[nat]])));
          sequenceB(minus_nat(n, one_nat), t, path, None, false,
                     Cursor(addB(s, v), env, rest))
        }
      case Underline(nat) =>
        {
          val (v, (env, rest)) =
            leaf(t, path, Underline(nat), l, ds,
                  src) : ((Option[blockNode[List[nat]]],
                           (List[(List[nat], (List[nat], List[nat]))],
                             List[List[nat]])));
          sequenceB(minus_nat(n, one_nat), t, path, None, false,
                     Cursor(addB(s, v), env, rest))
        }
      case RuleLine() =>
        {
          val (v, (env, rest)) =
            leaf(t, path, RuleLine(), l, ds,
                  src) : ((Option[blockNode[List[nat]]],
                           (List[(List[nat], (List[nat], List[nat]))],
                             List[List[nat]])));
          sequenceB(minus_nat(n, one_nat), t, path, None, false,
                     Cursor(addB(s, v), env, rest))
        }
      case Item(d, start, w, body) =>
        {
          val (Cursor(child, env, rest)) =
            sequenceB(minus_nat(n, one_nat), t, path ++ List(ItemFrame(w)),
                       Some[line](body),
                       list_all[nat](((c : nat) =>
                                       equal_nata(c,
           nat_of_integer(BigInt(32))) ||
 equal_nata(c, nat_of_integer(BigInt(9)))),
                                      content(body)),
                       Cursor(Siblings(Nil, None, false, false, false), ds,
                               src)) : cursorB;
          sequenceB(minus_nat(n, one_nat), t, path, None, false,
                     Cursor(addItem(s, d, start, child), env, rest))
        }
      case Prose() =>
        {
          val (v, (env, rest)) =
            leaf(t, path, Prose(), l, ds,
                  src) : ((Option[blockNode[List[nat]]],
                           (List[(List[nat], (List[nat], List[nat]))],
                             List[List[nat]])));
          sequenceB(minus_nat(n, one_nat), t, path, None, false,
                     Cursor(addB(s, v), env, rest))
        }
    })
                             })
                         }
                     })
                  }
    })

def extractBlocks(t : tables,
                   xs : List[nat]) : (List[blockNode[List[nat]]],
                                       List[(List[nat],
      (List[nat], List[nat]))])
  =
  {
    val src =
      splitGlyphs(xs, nat_of_integer(BigInt(10)), Nil, Nil) : (List[List[nat]])
    val rows =
      (nulla[nat](xs) ||
         equal_nata(last[nat](xs), nat_of_integer(BigInt(10))) match {
        case true => butlast[List[nat]](src) case false => src
        }) : (List[List[nat]])
    val (Cursor(s, ds, _)) =
      sequenceB(Suc(times_nat(nat_of_integer(BigInt(2)), size_list[nat](xs))),
                 t, Nil, None, false,
                 Cursor(Siblings(Nil, None, false, false, false), Nil,
                         rows)) : cursorB;
    (rev[blockNode[List[nat]]](flushB(s)),
      rev[(List[nat], (List[nat], List[nat]))](ds))
  }

def normalizeAcc(x0 : List[nat], cr : Boolean, acc : List[nat]) : List[nat] =
  (x0, cr, acc) match {
  case (Nil, cr, acc) => rev[nat](acc)
  case (c :: cs, cr, acc) =>
    normalizeAcc(cs, equal_nata(c, nat_of_integer(BigInt(13))),
                  (equal_nata(c, nat_of_integer(BigInt(10))) && cr match {
                    case true => acc
                    case false => (equal_nata(c,
       nat_of_integer(BigInt(13))) match {
                                    case true => nat_of_integer(BigInt(10))
                                    case false => scalar(c) }) ::
                                    acc
                    }))
}

def normalize(xs : List[nat]) : List[nat] = normalizeAcc(xs, false, Nil)

def treeOf(x0 : Option[datum]) : Option[blockNode[List[spanNode[address]]]] = x0
  match {
  case Some(TreeD(v)) => Some[blockNode[List[spanNode[address]]]](v)
  case None => None
  case Some(SourceD(va)) => None
  case Some(BlocksD(va)) => None
  case Some(BlockD(va)) => None
  case Some(TapeD(va)) => None
  case Some(KeysD(va)) => None
  case Some(ForestD(va)) => None
  case Some(DocumentD(va)) => None
  case Some(PairD(va, vb)) => None
}

def evaluate(t : tables, xa1 : flow, x : datum) : Option[datum] = (t, xa1, x)
  match {
  case (t, First(), x) => (x match {
                             case SourceD(_) => None
                             case BlocksD(_) => None
                             case BlockD(_) => None
                             case TapeD(_) => None
                             case KeysD(_) => None
                             case TreeD(_) => None
                             case ForestD(_) => None
                             case DocumentD(_) => None
                             case PairD(a, _) => Some[datum](a)
                           })
  case (t, Second(), x) => (x match {
                              case SourceD(_) => None
                              case BlocksD(_) => None
                              case BlockD(_) => None
                              case TapeD(_) => None
                              case KeysD(_) => None
                              case TreeD(_) => None
                              case ForestD(_) => None
                              case DocumentD(_) => None
                              case PairD(_, a) => Some[datum](a)
                            })
  case (t, Seq(f, g), x) =>
    bind[datum, datum](evaluate(t, f, x), ((a : datum) => evaluate(t, g, a)))
  case (t, Both(f, g), x) =>
    bind[datum,
          datum](evaluate(t, f, x),
                  ((a : datum) =>
                    bind[datum,
                          datum](evaluate(t, g, x),
                                  ((b : datum) => Some[datum](PairD(a, b))))))
  case (t, Each(f), x) =>
    (x match {
       case SourceD(_) => None
       case BlocksD(_) => None
       case BlockD(_) => None
       case TapeD(_) => None
       case KeysD(_) => None
       case TreeD(_) => None
       case ForestD(_) => None
       case DocumentD(_) => None
       case PairD(SourceD(_), _) => None
       case PairD(BlocksD(_), _) => None
       case PairD(BlockD(_), _) => None
       case PairD(TapeD(_), _) => None
       case PairD(KeysD(_), SourceD(_)) => None
       case PairD(KeysD(ks), BlocksD(bs)) =>
         map_option[List[blockNode[List[spanNode[address]]]],
                     datum](((a : List[blockNode[List[spanNode[address]]]]) =>
                              ForestD(a)),
                             those[blockNode[List[spanNode[address]]]](map[blockNode[List[nat]],
                                    Option[blockNode[List[spanNode[address]]]]](((b : blockNode[List[nat]])
   =>
  treeOf(evaluate(t, f, PairD(KeysD(ks), BlockD(b))))),
 bs)))
       case PairD(KeysD(_), BlockD(_)) => None
       case PairD(KeysD(_), TapeD(_)) => None
       case PairD(KeysD(_), KeysD(_)) => None
       case PairD(KeysD(_), TreeD(_)) => None
       case PairD(KeysD(_), ForestD(_)) => None
       case PairD(KeysD(_), DocumentD(_)) => None
       case PairD(KeysD(_), PairD(_, _)) => None
       case PairD(TreeD(_), _) => None
       case PairD(ForestD(_), _) => None
       case PairD(DocumentD(_), _) => None
       case PairD(PairD(_, _), _) => None
     })
  case (t, Normalize(), x) =>
    (x match {
       case SourceD(xs) => Some[datum](SourceD(normalize(xs)))
       case BlocksD(_) => None
       case BlockD(_) => None
       case TapeD(_) => None
       case KeysD(_) => None
       case TreeD(_) => None
       case ForestD(_) => None
       case DocumentD(_) => None
       case PairD(_, _) => None
     })
  case (t, Extract(), x) =>
    (x match {
       case SourceD(xs) =>
         {
           val (bs, ds) =
             extractBlocks(t, xs) : ((List[blockNode[List[nat]]],
                                      List[(List[nat],
     (List[nat], List[nat]))]));
           Some[datum](PairD(BlocksD(bs), TapeD(ds)))
         }
       case BlocksD(_) => None
       case BlockD(_) => None
       case TapeD(_) => None
       case KeysD(_) => None
       case TreeD(_) => None
       case ForestD(_) => None
       case DocumentD(_) => None
       case PairD(_, _) => None
     })
  case (t, Presence(), x) =>
    (x match {
       case SourceD(_) => None
       case BlocksD(_) => None
       case BlockD(_) => None
       case TapeD(ds) =>
         Some[datum](KeysD(map[(List[nat], (List[nat], List[nat])),
                                List[nat]](((a : (List[nat],
           (List[nat], List[nat])))
      =>
     fst[List[nat], (List[nat], List[nat])](a)),
    ds)))
       case KeysD(_) => None
       case TreeD(_) => None
       case ForestD(_) => None
       case DocumentD(_) => None
       case PairD(_, _) => None
     })
  case (t, BuildTree(), x) =>
    (x match {
       case SourceD(_) => None
       case BlocksD(_) => None
       case BlockD(_) => None
       case TapeD(_) => None
       case KeysD(_) => None
       case TreeD(_) => None
       case ForestD(_) => None
       case DocumentD(_) => None
       case PairD(SourceD(_), _) => None
       case PairD(BlocksD(_), _) => None
       case PairD(BlockD(_), _) => None
       case PairD(TapeD(_), _) => None
       case PairD(KeysD(_), SourceD(_)) => None
       case PairD(KeysD(_), BlocksD(_)) => None
       case PairD(KeysD(ks), BlockD(b)) =>
         Some[datum](TreeD(buildTree(t, ks, b)))
       case PairD(KeysD(_), TapeD(_)) => None
       case PairD(KeysD(_), KeysD(_)) => None
       case PairD(KeysD(_), TreeD(_)) => None
       case PairD(KeysD(_), ForestD(_)) => None
       case PairD(KeysD(_), DocumentD(_)) => None
       case PairD(KeysD(_), PairD(_, _)) => None
       case PairD(TreeD(_), _) => None
       case PairD(ForestD(_), _) => None
       case PairD(DocumentD(_), _) => None
       case PairD(PairD(_, _), _) => None
     })
  case (t, Document(), x) =>
    (x match {
       case SourceD(_) => None
       case BlocksD(_) => None
       case BlockD(_) => None
       case TapeD(_) => None
       case KeysD(_) => None
       case TreeD(_) => None
       case ForestD(_) => None
       case DocumentD(_) => None
       case PairD(SourceD(_), _) => None
       case PairD(BlocksD(_), _) => None
       case PairD(BlockD(_), _) => None
       case PairD(TapeD(_), SourceD(_)) => None
       case PairD(TapeD(_), BlocksD(_)) => None
       case PairD(TapeD(_), BlockD(_)) => None
       case PairD(TapeD(_), TapeD(_)) => None
       case PairD(TapeD(_), KeysD(_)) => None
       case PairD(TapeD(_), TreeD(_)) => None
       case PairD(TapeD(ds), ForestD(ts)) => Some[datum](DocumentD((ds, ts)))
       case PairD(TapeD(_), DocumentD(_)) => None
       case PairD(TapeD(_), PairD(_, _)) => None
       case PairD(KeysD(_), _) => None
       case PairD(TreeD(_), _) => None
       case PairD(ForestD(_), _) => None
       case PairD(DocumentD(_), _) => None
       case PairD(PairD(_, _), _) => None
     })
}

def forest : flow =
  Seq(Both(Seq(Second(), Presence()), First()), Each(BuildTree()))

def grammar : flow =
  Seq(Normalize(), Seq(Extract(), Seq(Both(Second(), forest), Document())))

def parse(t : tables,
           xs : List[nat]) : (List[(List[nat], (List[nat], List[nat]))],
                               List[blockNode[List[spanNode[address]]]])
  =
  (evaluate(t, grammar, SourceD(xs)) match {
     case None => (Nil, Nil)
     case Some(SourceD(_)) => (Nil, Nil)
     case Some(BlocksD(_)) => (Nil, Nil)
     case Some(BlockD(_)) => (Nil, Nil)
     case Some(TapeD(_)) => (Nil, Nil)
     case Some(KeysD(_)) => (Nil, Nil)
     case Some(TreeD(_)) => (Nil, Nil)
     case Some(ForestD(_)) => (Nil, Nil)
     case Some(DocumentD(doc)) => doc
     case Some(PairD(_, _)) => (Nil, Nil)
   })

def html(t : tables, xs : List[nat]) : List[nat] =
  render(resolveRefs(parse(t, xs)))

def map_sum[A, B, C, D](f1 : A => B, f2 : C => D, x2 : sum[A, C]) : sum[B, D] =
  (f1, f2, x2) match {
  case (f1, f2, Inl(a)) => Inl[B, D](f1(a))
  case (f1, f2, Inr(a)) => Inr[D, B](f2(a))
}

def wrapH(tag : (nat, List[nat]), atts : List[(nat, List[nat])],
           body : List[(nat, List[nat])]) : List[(nat, List[nat])]
  =
  List((zero_nat, List(nat_of_integer(BigInt(60)))), tag) ++
    (atts ++
      (List((zero_nat, List(nat_of_integer(BigInt(62))))) ++
        (body ++
          List((zero_nat,
                 List(nat_of_integer(BigInt(60)), nat_of_integer(BigInt(47)))),
                tag, (zero_nat, List(nat_of_integer(BigInt(62))))))))

def liH(t : Boolean,
         a : ((Boolean, (Boolean, (Boolean, Boolean))),
               (List[nat],
                 (List[(nat, List[nat])],
                   List[(nat, List[nat])])))) : List[(nat, List[nat])]
  =
  wrapH((zero_nat,
          ascii(List(Char(false, false, true, true, false, true, true, false),
                      Char(true, false, false, true, false, true, true,
                            false)))),
         Nil,
         (fst[Boolean,
               Boolean](snd[Boolean,
                             (Boolean,
                               Boolean)](snd[Boolean,
      (Boolean,
        (Boolean,
          Boolean))](fst[(Boolean, (Boolean, (Boolean, Boolean))),
                          (List[nat],
                            (List[(nat, List[nat])],
                              List[(nat, List[nat])]))](a)))) &&
            ! (t && fst[Boolean,
                         (Boolean,
                           Boolean)](snd[Boolean,
  (Boolean,
    (Boolean,
      Boolean))](fst[(Boolean, (Boolean, (Boolean, Boolean))),
                      (List[nat],
                        (List[(nat, List[nat])],
                          List[(nat, List[nat])]))](a)))) match {
           case true => List((zero_nat, List(nat_of_integer(BigInt(10)))))
           case false => Nil }) ++
           (t match {
             case true => snd[List[(nat, List[nat])],
                               List[(nat, List[nat])]](snd[List[nat],
                    (List[(nat, List[nat])],
                      List[(nat, List[nat])])](snd[(Boolean,
             (Boolean, (Boolean, Boolean))),
            (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))
             case false => fst[List[(nat, List[nat])],
                                List[(nat, List[nat])]](snd[List[nat],
                     (List[(nat, List[nat])],
                       List[(nat, List[nat])])](snd[(Boolean,
              (Boolean, (Boolean, Boolean))),
             (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))
             })) ++
    List((zero_nat, List(nat_of_integer(BigInt(10)))))

def opH(x0 : span_cell) : (nat, (nat, Boolean)) = x0 match {
  case GlyphToken(n) => (one_nat, (n, false))
  case EndPlain() => (nat_of_integer(BigInt(2)), (zero_nat, false))
  case EndCode() => (nat_of_integer(BigInt(3)), (zero_nat, false))
  case EndHTML() => (nat_of_integer(BigInt(4)), (zero_nat, false))
  case EndBreak(b) => (nat_of_integer(BigInt(5)), (zero_nat, b))
  case EndEmph(b) => (nat_of_integer(BigInt(6)), (zero_nat, b))
  case EndDirect(b) => (nat_of_integer(BigInt(7)), (zero_nat, b))
  case EndIndirect(b) => (nat_of_integer(BigInt(8)), (zero_nat, b))
  case AddNode() => (nat_of_integer(BigInt(9)), (zero_nat, false))
  case BeginText() => (zero_nat, (zero_nat, false))
  case BeginNodes() => (zero_nat, (zero_nat, false))
  case BeginStack() => (zero_nat, (zero_nat, false))
  case AddPiece() => (zero_nat, (zero_nat, false))
  case BeginWidth() => (zero_nat, (zero_nat, false))
  case IncWidth() => (zero_nat, (zero_nat, false))
  case EndWidth(v, va, vb) => (zero_nat, (zero_nat, false))
}

def oneH(f : (((Boolean, (Boolean, (Boolean, Boolean))),
               (List[nat],
                 (List[(nat, List[nat])], List[(nat, List[nat])])))) =>
               ((Boolean, (Boolean, (Boolean, Boolean))),
                 (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))),
          vs : List[((Boolean, (Boolean, (Boolean, Boolean))),
                      (List[nat],
                        (List[(nat, List[nat])],
                          List[(nat, List[nat])])))]) : List[((Boolean,
                        (Boolean, (Boolean, Boolean))),
                       (List[nat],
                         (List[(nat, List[nat])], List[(nat, List[nat])])))]
  =
  (vs match {
     case Nil => Nil
     case a :: b => f(a) :: b
   })

def twoH(f : (((Boolean, (Boolean, (Boolean, Boolean))),
               (List[nat],
                 (List[(nat, List[nat])], List[(nat, List[nat])])))) =>
               (((Boolean, (Boolean, (Boolean, Boolean))),
                 (List[nat],
                   (List[(nat, List[nat])], List[(nat, List[nat])])))) =>
                 ((Boolean, (Boolean, (Boolean, Boolean))),
                   (List[nat],
                     (List[(nat, List[nat])], List[(nat, List[nat])]))),
          vs : List[((Boolean, (Boolean, (Boolean, Boolean))),
                      (List[nat],
                        (List[(nat, List[nat])],
                          List[(nat, List[nat])])))]) : List[((Boolean,
                        (Boolean, (Boolean, Boolean))),
                       (List[nat],
                         (List[(nat, List[nat])], List[(nat, List[nat])])))]
  =
  (vs match {
     case Nil => Nil
     case List(_) => Nil
     case a :: b :: c => (f(a))(b) :: c
   })

def attrH(name : List[nat],
           body : List[(nat, List[nat])]) : List[(nat, List[nat])]
  =
  List((zero_nat, List(nat_of_integer(BigInt(32)))), (zero_nat, name),
        (zero_nat,
          List(nat_of_integer(BigInt(61)), nat_of_integer(BigInt(34))))) ++
    (body ++ List((zero_nat, List(nat_of_integer(BigInt(34))))))

def fragH(ds : List[(List[nat], (List[nat], List[nat]))],
           cmd : (nat, List[nat])) : List[nat]
  =
  {
    val (n, x) = cmd : ((nat, List[nat]));
    (equal_nata(n, zero_nat) match { case true => x
      case false => (equal_nata(n, one_nat) match { case true => escapeHTML(x)
                      case false => (equal_nata(n,
         nat_of_integer(BigInt(2))) match {
                                      case true => uri(x)
                                      case false => (equal_nata(n,
                         nat_of_integer(BigInt(3))) match {
              case true => titleAttr(x)
              case false => (equal_nata(n, nat_of_integer(BigInt(4))) match {
                              case true => uri(fst[List[nat],
            List[nat]](addressOf(ds, Indirect(x))))
                              case false => (equal_nata(n,
                 nat_of_integer(BigInt(5))) match {
      case true => titleAttr(snd[List[nat],
                                  List[nat]](addressOf(ds, Indirect(x))))
      case false => (equal_nata(n, nat_of_integer(BigInt(6))) match {
                      case true => languageAttr(x)
                      case false => (equal_nata(n,
         nat_of_integer(BigInt(7))) match {
                                      case true => nat_of_integer(BigInt(104)) ::
             decimal(one_nat, hd[nat](x))
                                      case false => (equal_nata(hd[nat](x),
                         one_nat) match {
              case true => Nil
              case false => attr(List(Char(true, true, false, false, true, true,
    true, false),
                                       Char(false, false, true, false, true,
     true, true, false),
                                       Char(true, false, false, false, false,
     true, true, false),
                                       Char(false, true, false, false, true,
     true, true, false),
                                       Char(false, false, true, false, true,
     true, true, false)),
                                  decimal(nat_of_integer(BigInt(9)),
   hd[nat](x)))
              })
                                      })
                      })
      })
                              })
              })
                                      })
                      })
      })
  }

def joinH(a : ((Boolean, (Boolean, (Boolean, Boolean))),
                (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))),
           b : ((Boolean, (Boolean, (Boolean, Boolean))),
                 (List[nat],
                   (List[(nat, List[nat])],
                     List[(nat, List[nat])])))) : ((Boolean,
             (Boolean, (Boolean, Boolean))),
            (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])])))
  =
  (fst[Boolean,
        (Boolean,
          (Boolean,
            Boolean))](fst[(Boolean, (Boolean, (Boolean, Boolean))),
                            (List[nat],
                              (List[(nat, List[nat])],
                                List[(nat, List[nat])]))](a)) match {
    case true => ((false,
                    (fst[Boolean,
                          (Boolean,
                            Boolean)](snd[Boolean,
   (Boolean,
     (Boolean,
       Boolean))](fst[(Boolean, (Boolean, (Boolean, Boolean))),
                       (List[nat],
                         (List[(nat, List[nat])],
                           List[(nat, List[nat])]))](a))),
                      (true,
                        (fst[Boolean,
                              Boolean](snd[Boolean,
    (Boolean,
      Boolean)](snd[Boolean,
                     (Boolean,
                       (Boolean,
                         Boolean))](fst[(Boolean,
  (Boolean, (Boolean, Boolean))),
 (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](b)))) match {
                          case true => snd[Boolean,
    Boolean](snd[Boolean,
                  (Boolean,
                    Boolean)](snd[Boolean,
                                   (Boolean,
                                     (Boolean,
                                       Boolean))](fst[(Boolean,
                (Boolean, (Boolean, Boolean))),
               (List[nat],
                 (List[(nat, List[nat])], List[(nat, List[nat])]))](b))))
                          case false => fst[Boolean,
     (Boolean,
       Boolean)](snd[Boolean,
                      (Boolean,
                        (Boolean,
                          Boolean))](fst[(Boolean,
   (Boolean, (Boolean, Boolean))),
  (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))
                          })))),
                   (Nil, (fst[List[(nat, List[nat])],
                               List[(nat, List[nat])]](snd[List[nat],
                    (List[(nat, List[nat])],
                      List[(nat, List[nat])])](snd[(Boolean,
             (Boolean, (Boolean, Boolean))),
            (List[nat],
              (List[(nat, List[nat])], List[(nat, List[nat])]))](a))) ++
                            fst[List[(nat, List[nat])],
                                 List[(nat,
List[nat])]](snd[List[nat],
                  (List[(nat, List[nat])],
                    List[(nat, List[nat])])](snd[(Boolean,
           (Boolean, (Boolean, Boolean))),
          (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](b))),
                           snd[List[(nat, List[nat])],
                                List[(nat, List[nat])]](snd[List[nat],
                     (List[(nat, List[nat])],
                       List[(nat, List[nat])])](snd[(Boolean,
              (Boolean, (Boolean, Boolean))),
             (List[nat],
               (List[(nat, List[nat])], List[(nat, List[nat])]))](a))) ++
                             ((fst[Boolean,
                                    (Boolean,
                                      Boolean)](snd[Boolean,
             (Boolean,
               (Boolean,
                 Boolean))](fst[(Boolean, (Boolean, (Boolean, Boolean))),
                                 (List[nat],
                                   (List[(nat, List[nat])],
                                     List[(nat, List[nat])]))](a))) &&
                                 fst[Boolean,
                                      Boolean](snd[Boolean,
            (Boolean,
              Boolean)](snd[Boolean,
                             (Boolean,
                               (Boolean,
                                 Boolean))](fst[(Boolean,
          (Boolean, (Boolean, Boolean))),
         (List[nat],
           (List[(nat, List[nat])], List[(nat, List[nat])]))](b)))) match {
                                case true => List((zero_nat,
            List(nat_of_integer(BigInt(10)))))
                                case false => Nil }) ++
                               snd[List[(nat, List[nat])],
                                    List[(nat,
   List[nat])]](snd[List[nat],
                     (List[(nat, List[nat])],
                       List[(nat, List[nat])])](snd[(Boolean,
              (Boolean, (Boolean, Boolean))),
             (List[nat],
               (List[(nat, List[nat])], List[(nat, List[nat])]))](b)))))))
    case false => ((false, (false, (false, false))),
                    (Nil, (liH(false, a) ++
                             fst[List[(nat, List[nat])],
                                  List[(nat,
 List[nat])]](snd[List[nat],
                   (List[(nat, List[nat])],
                     List[(nat, List[nat])])](snd[(Boolean,
            (Boolean, (Boolean, Boolean))),
           (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](b))),
                            liH(true, a) ++
                              snd[List[(nat, List[nat])],
                                   List[(nat,
  List[nat])]](snd[List[nat],
                    (List[(nat, List[nat])],
                      List[(nat, List[nat])])](snd[(Boolean,
             (Boolean, (Boolean, Boolean))),
            (List[nat],
              (List[(nat, List[nat])], List[(nat, List[nat])]))](b))))))
    })

def linkH(img : Boolean, url : (nat, List[nat]), title : (nat, List[nat]),
           a : ((Boolean, (Boolean, (Boolean, Boolean))),
                 (List[nat],
                   (List[(nat, List[nat])],
                     List[(nat, List[nat])])))) : ((Boolean,
             (Boolean, (Boolean, Boolean))),
            (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])])))
  =
  ((false, (false, (false, false))),
    (Nil, ((img match {
             case true => List((zero_nat,
                                 ascii(List(Char(false, false, true, true, true,
          true, false, false),
     Char(true, false, false, true, false, true, true, false),
     Char(true, false, true, true, false, true, true, false),
     Char(true, true, true, false, false, true, true, false))))) ++
                            (attrH(ascii(List(Char(true, true, false, false,
            true, true, true, false),
       Char(false, true, false, false, true, true, true, false),
       Char(true, true, false, false, false, true, true, false))),
                                    List(url)) ++
                              (attrH(ascii(List(Char(true, false, false, false,
              false, true, true, false),
         Char(false, false, true, true, false, true, true, false),
         Char(false, false, true, false, true, true, true, false))),
                                      snd[List[(nat, List[nat])],
   List[(nat, List[nat])]](snd[List[nat],
                                (List[(nat, List[nat])],
                                  List[(nat,
 List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                    (List[nat],
                      (List[(nat, List[nat])],
                        List[(nat, List[nat])]))](a)))) ++
                                List(title,
                                      (zero_nat,
ascii(List(Char(false, false, false, false, false, true, false, false),
            Char(true, true, true, true, false, true, false, false),
            Char(false, true, true, true, true, true, false, false)))))))
             case false => wrapH((zero_nat, List(nat_of_integer(BigInt(97)))),
                                  attrH(ascii(List(Char(false, false, false,
                 true, false, true, true, false),
            Char(false, true, false, false, true, true, true, false),
            Char(true, false, true, false, false, true, true, false),
            Char(false, true, true, false, false, true, true, false))),
 List(url)) ++
                                    List(title),
                                  fst[List[(nat, List[nat])],
                                       List[(nat,
      List[nat])]](snd[List[nat],
                        (List[(nat, List[nat])],
                          List[(nat, List[nat])])](snd[(Boolean,
                 (Boolean, (Boolean, Boolean))),
                (List[nat],
                  (List[(nat, List[nat])], List[(nat, List[nat])]))](a))))
             }),
            snd[List[(nat, List[nat])],
                 List[(nat, List[nat])]](snd[List[nat],
      (List[(nat, List[nat])],
        List[(nat, List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                                      (List[nat],
(List[(nat, List[nat])], List[(nat, List[nat])]))](a))))))

def listH(k : Option[nat], t : Boolean,
           a : ((Boolean, (Boolean, (Boolean, Boolean))),
                 (List[nat],
                   (List[(nat, List[nat])],
                     List[(nat, List[nat])])))) : ((Boolean,
             (Boolean, (Boolean, Boolean))),
            (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])])))
  =
  ((true, (false, (true, false))),
    (Nil, (wrapH((zero_nat,
                   (is_none[nat](k) match {
                     case true => ascii(List(Char(true, false, true, false,
           true, true, true, false),
      Char(false, false, true, true, false, true, true, false)))
                     case false => ascii(List(Char(true, true, true, true,
            false, true, true, false),
       Char(false, false, true, true, false, true, true, false)))
                     })),
                  (k match {
                     case None => Nil
                     case Some(n) => List((nat_of_integer(BigInt(8)), List(n)))
                   }),
                  (zero_nat, List(nat_of_integer(BigInt(10)))) ::
                    (t match {
                      case true => snd[List[(nat, List[nat])],
List[(nat, List[nat])]](snd[List[nat],
                             (List[(nat, List[nat])],
                               List[(nat, List[nat])])](snd[(Boolean,
                      (Boolean, (Boolean, Boolean))),
                     (List[nat],
                       (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))
                      case false => fst[List[(nat, List[nat])],
 List[(nat, List[nat])]](snd[List[nat],
                              (List[(nat, List[nat])],
                                List[(nat, List[nat])])](snd[(Boolean,
                       (Boolean, (Boolean, Boolean))),
                      (List[nat],
                        (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))
                      })) ++
             List((zero_nat, List(nat_of_integer(BigInt(10))))),
            wrapH((zero_nat,
                    (is_none[nat](k) match {
                      case true => ascii(List(Char(true, false, true, false,
            true, true, true, false),
       Char(false, false, true, true, false, true, true, false)))
                      case false => ascii(List(Char(true, true, true, true,
             false, true, true, false),
        Char(false, false, true, true, false, true, true, false)))
                      })),
                   (k match {
                      case None => Nil
                      case Some(n) => List((nat_of_integer(BigInt(8)), List(n)))
                    }),
                   (zero_nat, List(nat_of_integer(BigInt(10)))) ::
                     (t match {
                       case true => snd[List[(nat, List[nat])],
 List[(nat, List[nat])]](snd[List[nat],
                              (List[(nat, List[nat])],
                                List[(nat, List[nat])])](snd[(Boolean,
                       (Boolean, (Boolean, Boolean))),
                      (List[nat],
                        (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))
                       case false => fst[List[(nat, List[nat])],
  List[(nat, List[nat])]](snd[List[nat],
                               (List[(nat, List[nat])],
                                 List[(nat,
List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                   (List[nat],
                     (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))
                       })) ++
              List((zero_nat, List(nat_of_integer(BigInt(10))))))))

def playH(ds : List[(List[nat], (List[nat], List[nat]))],
           cs : List[(nat, List[nat])]) : List[nat]
  =
  maps[(nat, List[nat]), nat](((a : (nat, List[nat])) => fragH(ds, a)), cs)

def textB[A](xs : List[nat]) : List[sum[tagB, A]] =
  map[nat, sum[tagB, A]](((c : nat) => Inl[tagB, A](LetterT(c))), xs) ++
    List(Inl[tagB, A](EndT()))

def threeH(f : (((Boolean, (Boolean, (Boolean, Boolean))),
                 (List[nat],
                   (List[(nat, List[nat])], List[(nat, List[nat])])))) =>
                 (((Boolean, (Boolean, (Boolean, Boolean))),
                   (List[nat],
                     (List[(nat, List[nat])], List[(nat, List[nat])])))) =>
                   (((Boolean, (Boolean, (Boolean, Boolean))),
                     (List[nat],
                       (List[(nat, List[nat])], List[(nat, List[nat])])))) =>
                     ((Boolean, (Boolean, (Boolean, Boolean))),
                       (List[nat],
                         (List[(nat, List[nat])], List[(nat, List[nat])]))),
            vs : List[((Boolean, (Boolean, (Boolean, Boolean))),
                        (List[nat],
                          (List[(nat, List[nat])],
                            List[(nat, List[nat])])))]) : List[((Boolean,
                          (Boolean, (Boolean, Boolean))),
                         (List[nat],
                           (List[(nat, List[nat])], List[(nat, List[nat])])))]
  =
  (vs match {
     case Nil => Nil
     case List(_) => Nil
     case List(_, _) => Nil
     case a :: b :: c :: d => ((f(a))(b))(c) :: d
   })

def spanStepH(opn : (nat, (nat, Boolean)),
               vs : List[((Boolean, (Boolean, (Boolean, Boolean))),
                           (List[nat],
                             (List[(nat, List[nat])],
                               List[(nat, List[nat])])))]) : List[((Boolean,
                             (Boolean, (Boolean, Boolean))),
                            (List[nat],
                              (List[(nat, List[nat])],
                                List[(nat, List[nat])])))]
  =
  {
    val (j, (n, b)) = opn : ((nat, (nat, Boolean)));
    (equal_nata(j, one_nat) match {
      case true => oneH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
                                (List[nat],
                                  (List[(nat, List[nat])],
                                    List[(nat, List[nat])]))))
                           =>
                          ((false, (false, (false, false))),
                            (n :: fst[List[nat],
                                       (List[(nat, List[nat])],
 List[(nat, List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                               (List[nat],
                                 (List[(nat, List[nat])],
                                   List[(nat, List[nat])]))](a)),
                              (Nil, Nil)))),
                         vs)
      case false => (equal_nata(j, nat_of_integer(BigInt(2))) match {
                      case true => oneH(((a : ((Boolean,
         (Boolean, (Boolean, Boolean))),
        (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))))
   =>
  ((false, (false, (false, false))),
    (Nil, (List((one_nat,
                  fst[List[nat],
                       (List[(nat, List[nat])],
                         List[(nat, List[nat])])](snd[(Boolean,
                (Boolean, (Boolean, Boolean))),
               (List[nat],
                 (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))),
            List((one_nat,
                   fst[List[nat],
                        (List[(nat, List[nat])],
                          List[(nat, List[nat])])](snd[(Boolean,
                 (Boolean, (Boolean, Boolean))),
                (List[nat],
                  (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))))))),
 vs)
                      case false => (equal_nata(j,
         nat_of_integer(BigInt(3))) match {
                                      case true => oneH(((a : ((Boolean,
                         (Boolean, (Boolean, Boolean))),
                        (List[nat],
                          (List[(nat, List[nat])], List[(nat, List[nat])]))))
                   =>
                  ((false, (false, (false, false))),
                    (Nil, (wrapH((zero_nat,
                                   ascii(List(Char(true, true, false, false,
            false, true, true, false),
       Char(true, true, true, true, false, true, true, false),
       Char(false, false, true, false, false, true, true, false),
       Char(true, false, true, false, false, true, true, false)))),
                                  Nil,
                                  List((one_nat,
 fst[List[nat],
      (List[(nat, List[nat])],
        List[(nat, List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                                      (List[nat],
(List[(nat, List[nat])], List[(nat, List[nat])]))](a))))),
                            List((one_nat,
                                   fst[List[nat],
(List[(nat, List[nat])],
  List[(nat, List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                                (List[nat],
                                  (List[(nat, List[nat])],
                                    List[(nat, List[nat])]))](a)))))))),
                 vs)
                                      case false => (equal_nata(j,
                         nat_of_integer(BigInt(4))) match {
              case true => oneH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
(List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))))
                                   =>
                                  ((false, (false, (false, false))),
                                    (Nil, (List((zero_nat,
          fst[List[nat],
               (List[(nat, List[nat])],
                 List[(nat, List[nat])])](snd[(Boolean,
        (Boolean, (Boolean, Boolean))),
       (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))),
    List((one_nat,
           fst[List[nat],
                (List[(nat, List[nat])],
                  List[(nat, List[nat])])](snd[(Boolean,
         (Boolean, (Boolean, Boolean))),
        (List[nat],
          (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))))))),
                                 vs)
              case false => (equal_nata(j, nat_of_integer(BigInt(5))) match {
                              case true => ((false, (false, (false, false))),
     (Nil, ((b match {
              case true => List((zero_nat,
                                  ascii(List(Char(false, false, true, true,
           true, true, false, false),
      Char(false, true, false, false, false, true, true, false),
      Char(false, true, false, false, true, true, true, false),
      Char(false, false, false, false, false, true, false, false),
      Char(true, true, true, true, false, true, false, false),
      Char(false, true, true, true, true, true, false, false)))),
                                 (zero_nat, List(nat_of_integer(BigInt(10)))))
              case false => List((zero_nat, List(nat_of_integer(BigInt(10)))))
              }),
             List((zero_nat, List(nat_of_integer(BigInt(10)))))))) ::
     vs
                              case false => (equal_nata(j,
                 nat_of_integer(BigInt(6))) match {
      case true => oneH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
                                (List[nat],
                                  (List[(nat, List[nat])],
                                    List[(nat, List[nat])]))))
                           =>
                          ((false, (false, (false, false))),
                            (Nil, (wrapH((zero_nat,
   (b match {
     case true => ascii(List(Char(true, true, false, false, true, true, true,
                                   false),
                              Char(false, false, true, false, true, true, true,
                                    false),
                              Char(false, true, false, false, true, true, true,
                                    false),
                              Char(true, true, true, true, false, true, true,
                                    false),
                              Char(false, true, true, true, false, true, true,
                                    false),
                              Char(true, true, true, false, false, true, true,
                                    false)))
     case false => ascii(List(Char(true, false, true, false, false, true, true,
                                    false),
                               Char(true, false, true, true, false, true, true,
                                     false)))
     })),
  Nil,
  fst[List[(nat, List[nat])],
       List[(nat, List[nat])]](snd[List[nat],
                                    (List[(nat, List[nat])],
                                      List[(nat,
     List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                        (List[nat],
                          (List[(nat, List[nat])],
                            List[(nat, List[nat])]))](a)))),
                                    snd[List[(nat, List[nat])],
 List[(nat, List[nat])]](snd[List[nat],
                              (List[(nat, List[nat])],
                                List[(nat, List[nat])])](snd[(Boolean,
                       (Boolean, (Boolean, Boolean))),
                      (List[nat],
                        (List[(nat, List[nat])],
                          List[(nat, List[nat])]))](a))))))),
                         vs)
      case false => (equal_nata(j, nat_of_integer(BigInt(7))) match {
                      case true => threeH(((t : ((Boolean,
           (Boolean, (Boolean, Boolean))),
          (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))))
     =>
    (u : ((Boolean, (Boolean, (Boolean, Boolean))),
           (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))))
      =>
    ((a : ((Boolean, (Boolean, (Boolean, Boolean))),
            (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))))
       =>
      linkH(b, (nat_of_integer(BigInt(2)),
                 fst[List[nat],
                      (List[(nat, List[nat])],
                        List[(nat, List[nat])])](snd[(Boolean,
               (Boolean, (Boolean, Boolean))),
              (List[nat],
                (List[(nat, List[nat])], List[(nat, List[nat])]))](u))),
             (nat_of_integer(BigInt(3)),
               fst[List[nat],
                    (List[(nat, List[nat])],
                      List[(nat, List[nat])])](snd[(Boolean,
             (Boolean, (Boolean, Boolean))),
            (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](t))),
             a))),
   vs)
                      case false => (equal_nata(j,
         nat_of_integer(BigInt(8))) match {
                                      case true => twoH(((k : ((Boolean,
                         (Boolean, (Boolean, Boolean))),
                        (List[nat],
                          (List[(nat, List[nat])], List[(nat, List[nat])]))))
                   =>
                  ((a : ((Boolean, (Boolean, (Boolean, Boolean))),
                          (List[nat],
                            (List[(nat, List[nat])], List[(nat, List[nat])]))))
                     =>
                    linkH(b, (nat_of_integer(BigInt(4)),
                               fst[List[nat],
                                    (List[(nat, List[nat])],
                                      List[(nat,
     List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                        (List[nat],
                          (List[(nat, List[nat])],
                            List[(nat, List[nat])]))](k))),
                           (nat_of_integer(BigInt(5)),
                             fst[List[nat],
                                  (List[(nat, List[nat])],
                                    List[(nat,
   List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                      (List[nat],
                        (List[(nat, List[nat])], List[(nat, List[nat])]))](k))),
                           a))),
                 vs)
                                      case false => (equal_nata(j,
                         nat_of_integer(BigInt(9))) match {
              case true => twoH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
(List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))))
                                   =>
                                  (d : ((Boolean,
  (Boolean, (Boolean, Boolean))),
 (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))))
                                    =>
                                  ((false, (false, (false, false))),
                                    (Nil, (fst[List[(nat, List[nat])],
        List[(nat, List[nat])]](snd[List[nat],
                                     (List[(nat, List[nat])],
                                       List[(nat,
      List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                         (List[nat],
                           (List[(nat, List[nat])],
                             List[(nat, List[nat])]))](a))) ++
     fst[List[(nat, List[nat])],
          List[(nat, List[nat])]](snd[List[nat],
                                       (List[(nat, List[nat])],
 List[(nat, List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                               (List[nat],
                                 (List[(nat, List[nat])],
                                   List[(nat, List[nat])]))](d))),
    snd[List[(nat, List[nat])],
         List[(nat, List[nat])]](snd[List[nat],
                                      (List[(nat, List[nat])],
List[(nat, List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                              (List[nat],
                                (List[(nat, List[nat])],
                                  List[(nat, List[nat])]))](a))) ++
      snd[List[(nat, List[nat])],
           List[(nat, List[nat])]](snd[List[nat],
(List[(nat, List[nat])],
  List[(nat, List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                                (List[nat],
                                  (List[(nat, List[nat])],
                                    List[(nat, List[nat])]))](d))))))),
                                 vs)
              case false => ((false, (false, (false, false))),
                              (Nil, (Nil, Nil))) ::
                              vs
              })
                                      })
                      })
      })
                              })
              })
                                      })
                      })
      })
  }

def spansH(ops : List[(nat, (nat, Boolean))]) : List[(nat, List[nat])] =
  fst[List[(nat, List[nat])],
       List[(nat, List[nat])]](snd[List[nat],
                                    (List[(nat, List[nat])],
                                      List[(nat,
     List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                        (List[nat],
                          (List[(nat, List[nat])],
                            List[(nat, List[nat])]))](hd[((Boolean,
                    (Boolean, (Boolean, Boolean))),
                   (List[nat],
                     (List[(nat, List[nat])],
                       List[(nat, List[nat])])))](fold[(nat, (nat, Boolean)),
                List[((Boolean, (Boolean, (Boolean, Boolean))),
                       (List[nat],
                         (List[(nat, List[nat])],
                           List[(nat, List[nat])])))]](((a : (nat,
                       (nat, Boolean)))
                  =>
                 (b : List[((Boolean, (Boolean, (Boolean, Boolean))),
                             (List[nat],
                               (List[(nat, List[nat])],
                                 List[(nat, List[nat])])))])
                   =>
                 spanStepH(a, b)),
                ops, Nil)))))

def chunks[A](xs : List[List[sum[tagB, A]]]) : List[sum[tagB, A]] =
  foldr[List[sum[tagB, A]],
         List[sum[tagB,
                   A]]](((w : List[sum[tagB, A]]) =>
                          (ws : List[sum[tagB, A]]) =>
                          Inl[tagB, A](MoreT()) :: w ++ ws),
                         xs, List(Inl[tagB, A](EndT())))

def events[A](x0 : blockNode[A]) : List[sum[tagB, A]] = x0 match {
  case Paragraph(x) => List(Inl[tagB, A](ParaT()), Inr[A, tagB](x))
  case Header(k, x) => List(Inl[tagB, A](HeadT(k)), Inr[A, tagB](x))
  case Thematic() => List(Inl[tagB, A](RuleT()))
  case CodeBlock(a, b) => Inl[tagB, A](CodeT()) :: textB[A](a) ++ textB[A](b)
  case RawBlock(a) => Inl[tagB, A](RawT()) :: textB[A](a)
  case Quote(bs) =>
    Inl[tagB, A](QuoteT()) ::
      chunks[A](map[blockNode[A],
                     List[sum[tagB,
                               A]]](((a : blockNode[A]) => events[A](a)), bs))
  case Listing(k, t, bss) =>
    Inl[tagB, A](ListT(k, t)) ::
      chunks[A](map[List[List[sum[tagB, A]]],
                     List[sum[tagB,
                               A]]](((a : List[List[sum[tagB, A]]]) =>
                                      chunks[A](a)),
                                     map[List[blockNode[A]],
  List[List[sum[tagB,
                 A]]]](((a : List[blockNode[A]]) =>
                         map[blockNode[A],
                              List[sum[tagB,
A]]](((aa : blockNode[A]) => events[A](aa)), a)),
                        bss)))
}

def streamB[A](bs : List[blockNode[A]]) : List[sum[tagB, A]] =
  chunks[A](map[blockNode[A],
                 List[sum[tagB, A]]](((a : blockNode[A]) => events[A](a)), bs))

def documentG(t : tables,
               xs : List[nat]) : (List[(List[nat], (List[nat], List[nat]))],
                                   List[blockNode[List[spanNode[address]]]])
  =
  {
    val (bs, ds) =
      extractBlocks(t, xs) : ((List[blockNode[List[nat]]],
                               List[(List[nat], (List[nat], List[nat]))]));
    (ds, map[blockNode[List[nat]],
              blockNode[List[spanNode[address]]]](((a : blockNode[List[nat]]) =>
            buildTree(t, map[(List[nat], (List[nat], List[nat])),
                              List[nat]](((aa : (List[nat],
          (List[nat], List[nat])))
    =>
   fst[List[nat], (List[nat], List[nat])](aa)),
  ds),
                       a)),
           bs))
  }

def node_sequence(xs : List[List[span_cell]]) : List[span_cell] =
  BeginNodes() ::
    maps[List[span_cell],
          span_cell](((x : List[span_cell]) => x ++ List(AddNode())),
                      rev[List[span_cell]](xs))

def text_cells(xs : List[nat]) : List[span_cell] =
  BeginText() :: map[nat, span_cell](((a : nat) => GlyphToken(a)), rev[nat](xs))

def address_cells(b : Boolean, x1 : address) : List[span_cell] = (b, x1) match {
  case (b, Direct((url, title))) =>
    text_cells(url) ++ (text_cells(title) ++ List(EndDirect(b)))
  case (b, Indirect(key)) => text_cells(key) ++ List(EndIndirect(b))
}

def enc_span(x0 : spanNode[address]) : List[span_cell] = x0 match {
  case Plain(s) => text_cells(s) ++ List(EndPlain())
  case InlineCode(s) => text_cells(s) ++ List(EndCode())
  case InlineHTML(s) => text_cells(s) ++ List(EndHTML())
  case Break(b) => List(EndBreak(b))
  case Emphasis(b, xs) =>
    node_sequence(map[spanNode[address],
                       List[span_cell]](((a : spanNode[address]) =>
  enc_span(a)),
 xs)) ++
      List(EndEmph(b))
  case Link(b, d, xs) =>
    node_sequence(map[spanNode[address],
                       List[span_cell]](((a : spanNode[address]) =>
  enc_span(a)),
 xs)) ++
      address_cells(b, d)
}

def enc_nodes(xs : List[spanNode[address]]) : List[span_cell] =
  node_sequence(map[spanNode[address],
                     List[span_cell]](((a : spanNode[address]) => enc_span(a)),
                                       xs))

def blockStepH(e : sum[tagB, List[(nat, List[nat])]],
                vs : List[((Boolean, (Boolean, (Boolean, Boolean))),
                            (List[nat],
                              (List[(nat, List[nat])],
                                List[(nat, List[nat])])))]) : List[((Boolean,
                              (Boolean, (Boolean, Boolean))),
                             (List[nat],
                               (List[(nat, List[nat])],
                                 List[(nat, List[nat])])))]
  =
  (e match {
     case Inl(ParaT()) =>
       oneH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
                    (List[nat],
                      (List[(nat, List[nat])], List[(nat, List[nat])]))))
               =>
              ((true, (true, (true, true))),
                (Nil, (wrapH((zero_nat, List(nat_of_integer(BigInt(112)))), Nil,
                              fst[List[(nat, List[nat])],
                                   List[(nat,
  List[nat])]](snd[List[nat],
                    (List[(nat, List[nat])],
                      List[(nat, List[nat])])](snd[(Boolean,
             (Boolean, (Boolean, Boolean))),
            (List[nat],
              (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))) ++
                         List((zero_nat, List(nat_of_integer(BigInt(10))))),
                        fst[List[(nat, List[nat])],
                             List[(nat, List[nat])]](snd[List[nat],
                  (List[(nat, List[nat])],
                    List[(nat, List[nat])])](snd[(Boolean,
           (Boolean, (Boolean, Boolean))),
          (List[nat],
            (List[(nat, List[nat])], List[(nat, List[nat])]))](a))))))),
             vs)
     case Inl(HeadT(k)) =>
       oneH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
                    (List[nat],
                      (List[(nat, List[nat])], List[(nat, List[nat])]))))
               =>
              ((true, (false, (true, false))),
                (Nil, (wrapH((nat_of_integer(BigInt(7)), List(k)), Nil,
                              fst[List[(nat, List[nat])],
                                   List[(nat,
  List[nat])]](snd[List[nat],
                    (List[(nat, List[nat])],
                      List[(nat, List[nat])])](snd[(Boolean,
             (Boolean, (Boolean, Boolean))),
            (List[nat],
              (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))) ++
                         List((zero_nat, List(nat_of_integer(BigInt(10))))),
                        wrapH((nat_of_integer(BigInt(7)), List(k)), Nil,
                               fst[List[(nat, List[nat])],
                                    List[(nat,
   List[nat])]](snd[List[nat],
                     (List[(nat, List[nat])],
                       List[(nat, List[nat])])](snd[(Boolean,
              (Boolean, (Boolean, Boolean))),
             (List[nat],
               (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))) ++
                          List((zero_nat,
                                 List(nat_of_integer(BigInt(10))))))))),
             vs)
     case Inl(RuleT()) =>
       ((true, (false, (true, false))),
         (Nil, (List((zero_nat,
                       ascii(List(Char(false, false, true, true, true, true,
false, false),
                                   Char(false, false, false, true, false, true,
 true, false),
                                   Char(false, true, false, false, true, true,
 true, false),
                                   Char(false, false, false, false, false, true,
 false, false),
                                   Char(true, true, true, true, false, true,
 false, false),
                                   Char(false, true, true, true, true, true,
 false, false)))),
                      (zero_nat, List(nat_of_integer(BigInt(10))))),
                 List((zero_nat,
                        ascii(List(Char(false, false, true, true, true, true,
 false, false),
                                    Char(false, false, false, true, false, true,
  true, false),
                                    Char(false, true, false, false, true, true,
  true, false),
                                    Char(false, false, false, false, false,
  true, false, false),
                                    Char(true, true, true, true, false, true,
  false, false),
                                    Char(false, true, true, true, true, true,
  false, false)))),
                       (zero_nat, List(nat_of_integer(BigInt(10)))))))) ::
         vs
     case Inl(CodeT()) =>
       twoH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
                    (List[nat],
                      (List[(nat, List[nat])], List[(nat, List[nat])]))))
               =>
              (b : ((Boolean, (Boolean, (Boolean, Boolean))),
                     (List[nat],
                       (List[(nat, List[nat])], List[(nat, List[nat])]))))
                =>
              ((true, (false, (true, false))),
                (Nil, (wrapH((zero_nat,
                               ascii(List(Char(false, false, false, false, true,
        true, true, false),
   Char(false, true, false, false, true, true, true, false),
   Char(true, false, true, false, false, true, true, false)))),
                              Nil,
                              wrapH((zero_nat,
                                      ascii(List(Char(true, true, false, false,
               false, true, true, false),
          Char(true, true, true, true, false, true, true, false),
          Char(false, false, true, false, false, true, true, false),
          Char(true, false, true, false, false, true, true, false)))),
                                     List((nat_of_integer(BigInt(6)),
    fst[List[nat],
         (List[(nat, List[nat])],
           List[(nat, List[nat])])](snd[(Boolean,
  (Boolean, (Boolean, Boolean))),
 (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))),
                                     List((one_nat,
    fst[List[nat],
         (List[(nat, List[nat])],
           List[(nat, List[nat])])](snd[(Boolean,
  (Boolean, (Boolean, Boolean))),
 (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](b)))))) ++
                         List((zero_nat, List(nat_of_integer(BigInt(10))))),
                        wrapH((zero_nat,
                                ascii(List(Char(false, false, false, false,
         true, true, true, false),
    Char(false, true, false, false, true, true, true, false),
    Char(true, false, true, false, false, true, true, false)))),
                               Nil,
                               wrapH((zero_nat,
                                       ascii(List(Char(true, true, false, false,
                false, true, true, false),
           Char(true, true, true, true, false, true, true, false),
           Char(false, false, true, false, false, true, true, false),
           Char(true, false, true, false, false, true, true, false)))),
                                      List((nat_of_integer(BigInt(6)),
     fst[List[nat],
          (List[(nat, List[nat])],
            List[(nat, List[nat])])](snd[(Boolean,
   (Boolean, (Boolean, Boolean))),
  (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))),
                                      List((one_nat,
     fst[List[nat],
          (List[(nat, List[nat])],
            List[(nat, List[nat])])](snd[(Boolean,
   (Boolean, (Boolean, Boolean))),
  (List[nat], (List[(nat, List[nat])], List[(nat, List[nat])]))](b)))))) ++
                          List((zero_nat,
                                 List(nat_of_integer(BigInt(10))))))))),
             vs)
     case Inl(RawT()) =>
       oneH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
                    (List[nat],
                      (List[(nat, List[nat])], List[(nat, List[nat])]))))
               =>
              ((true, (false, (true, false))),
                (Nil, (List((zero_nat,
                              fst[List[nat],
                                   (List[(nat, List[nat])],
                                     List[(nat,
    List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                       (List[nat],
                         (List[(nat, List[nat])],
                           List[(nat, List[nat])]))](a)))),
                        List((zero_nat,
                               fst[List[nat],
                                    (List[(nat, List[nat])],
                                      List[(nat,
     List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                        (List[nat],
                          (List[(nat, List[nat])],
                            List[(nat, List[nat])]))](a)))))))),
             vs)
     case Inl(QuoteT()) =>
       oneH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
                    (List[nat],
                      (List[(nat, List[nat])], List[(nat, List[nat])]))))
               =>
              ((true, (false, (true, false))),
                (Nil, (wrapH((zero_nat,
                               ascii(List(Char(false, true, false, false, false,
        true, true, false),
   Char(false, false, true, true, false, true, true, false),
   Char(true, true, true, true, false, true, true, false),
   Char(true, true, false, false, false, true, true, false),
   Char(true, true, false, true, false, true, true, false),
   Char(true, false, false, false, true, true, true, false),
   Char(true, false, true, false, true, true, true, false),
   Char(true, true, true, true, false, true, true, false),
   Char(false, false, true, false, true, true, true, false),
   Char(true, false, true, false, false, true, true, false)))),
                              Nil,
                              (zero_nat, List(nat_of_integer(BigInt(10)))) ::
                                fst[List[(nat, List[nat])],
                                     List[(nat,
    List[nat])]](snd[List[nat],
                      (List[(nat, List[nat])],
                        List[(nat, List[nat])])](snd[(Boolean,
               (Boolean, (Boolean, Boolean))),
              (List[nat],
                (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))) ++
                         List((zero_nat, List(nat_of_integer(BigInt(10))))),
                        wrapH((zero_nat,
                                ascii(List(Char(false, true, false, false,
         false, true, true, false),
    Char(false, false, true, true, false, true, true, false),
    Char(true, true, true, true, false, true, true, false),
    Char(true, true, false, false, false, true, true, false),
    Char(true, true, false, true, false, true, true, false),
    Char(true, false, false, false, true, true, true, false),
    Char(true, false, true, false, true, true, true, false),
    Char(true, true, true, true, false, true, true, false),
    Char(false, false, true, false, true, true, true, false),
    Char(true, false, true, false, false, true, true, false)))),
                               Nil,
                               (zero_nat, List(nat_of_integer(BigInt(10)))) ::
                                 fst[List[(nat, List[nat])],
                                      List[(nat,
     List[nat])]](snd[List[nat],
                       (List[(nat, List[nat])],
                         List[(nat, List[nat])])](snd[(Boolean,
                (Boolean, (Boolean, Boolean))),
               (List[nat],
                 (List[(nat, List[nat])], List[(nat, List[nat])]))](a)))) ++
                          List((zero_nat,
                                 List(nat_of_integer(BigInt(10))))))))),
             vs)
     case Inl(ListT(k, t)) =>
       oneH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
                    (List[nat],
                      (List[(nat, List[nat])], List[(nat, List[nat])]))))
               =>
              listH(k, t, a)),
             vs)
     case Inl(MoreT()) =>
       twoH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
                    (List[nat],
                      (List[(nat, List[nat])], List[(nat, List[nat])]))))
               =>
              (b : ((Boolean, (Boolean, (Boolean, Boolean))),
                     (List[nat],
                       (List[(nat, List[nat])], List[(nat, List[nat])]))))
                =>
              joinH(a, b)),
             vs)
     case Inl(EndT()) =>
       ((false, (false, (false, false))), (Nil, (Nil, Nil))) :: vs
     case Inl(LetterT(n)) =>
       oneH(((a : ((Boolean, (Boolean, (Boolean, Boolean))),
                    (List[nat],
                      (List[(nat, List[nat])], List[(nat, List[nat])]))))
               =>
              ((false, (false, (false, false))),
                (n :: fst[List[nat],
                           (List[(nat, List[nat])],
                             List[(nat, List[nat])])](snd[(Boolean,
                    (Boolean, (Boolean, Boolean))),
                   (List[nat],
                     (List[(nat, List[nat])], List[(nat, List[nat])]))](a)),
                  (Nil, Nil)))),
             vs)
     case Inr(v) => ((false, (false, (false, false))), (Nil, (v, Nil))) :: vs
   })

def lbHtml(t : tables, xs : List[nat]) : List[nat] =
  {
    val d =
      documentG(t, normalize(xs)) : ((List[(List[nat], (List[nat], List[nat]))],
                                      List[blockNode[List[spanNode[address]]]]));
    playH(fst[List[(List[nat], (List[nat], List[nat]))],
               List[blockNode[List[spanNode[address]]]]](d),
           fst[List[(nat, List[nat])],
                List[(nat, List[nat])]](snd[List[nat],
     (List[(nat, List[nat])],
       List[(nat, List[nat])])](snd[(Boolean, (Boolean, (Boolean, Boolean))),
                                     (List[nat],
                                       (List[(nat, List[nat])],
 List[(nat, List[nat])]))](hd[((Boolean, (Boolean, (Boolean, Boolean))),
                                (List[nat],
                                  (List[(nat, List[nat])],
                                    List[(nat,
   List[nat])])))](foldr[sum[tagB, List[spanNode[address]]],
                          List[((Boolean, (Boolean, (Boolean, Boolean))),
                                 (List[nat],
                                   (List[(nat, List[nat])],
                                     List[(nat,
    List[nat])])))]](comp[sum[tagB, List[(nat, List[nat])]],
                           (List[((Boolean, (Boolean, (Boolean, Boolean))),
                                   (List[nat],
                                     (List[(nat, List[nat])],
                                       List[(nat, List[nat])])))]) =>
                             List[((Boolean, (Boolean, (Boolean, Boolean))),
                                    (List[nat],
                                      (List[(nat, List[nat])],
List[(nat, List[nat])])))],
                           sum[tagB,
                                List[spanNode[address]]]](((a : sum[tagB,
                             List[(nat, List[nat])]])
                     =>
                    (b : List[((Boolean, (Boolean, (Boolean, Boolean))),
                                (List[nat],
                                  (List[(nat, List[nat])],
                                    List[(nat, List[nat])])))])
                      =>
                    blockStepH(a, b)),
                   ((a : sum[tagB, List[spanNode[address]]]) =>
                     map_sum[tagB, tagB, List[spanNode[address]],
                              List[(nat, List[nat])]](id[tagB],
               ((xsa : List[spanNode[address]]) =>
                 spansH(map[span_cell,
                             (nat, (nat, Boolean))](((aa : span_cell) =>
              opH(aa)),
             enc_nodes(xsa)))),
               a))),
                      streamB[List[spanNode[address]]](snd[List[(List[nat],
                          (List[nat], List[nat]))],
                    List[blockNode[List[spanNode[address]]]]](d)),
                      Nil))))))
  }

} /* object CommonMark */
