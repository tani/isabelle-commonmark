#!/usr/bin/env python3
"""Create an instrumented copy of the exported CommonMark converter.

The tracked file generated/code/CommonMark.scala is never modified. Every
expected text pattern must occur exactly once; otherwise the script exits
non-zero and reports the missing pattern.
"""
from pathlib import Path
import hashlib
import sys

ROOT = Path(__file__).resolve().parents[3]
SRC = ROOT / "generated/code/CommonMark.scala"
OUT = ROOT / "build/scaling/CommonMarkCounted.scala"


def replace_once(text, old, new, label):
    n = text.count(old)
    if n != 1:
        raise SystemExit(
            f"patch_commonmark: expected exactly one occurrence of {label}, found {n}")
    return text.replace(old, new, 1)


def main():
    text = SRC.read_text(encoding="utf-8")
    text = replace_once(text, "object CommonMark {\n",
                        "object CommonMarkCounted {\n"
                        "  var stepCount: scala.Long = 0L\n", "object header")

    run_header = (
        "def opt_run[A : equal, B,\n"
        "             C](b : nat, x1 : phrase[A, B, C],\n"
        "                 st : opt_state[A, B, C]) : Option[opt_state[A, B, C]]\n"
        "  =\n")
    run_wrapper = (
        "def opt_run[A : equal, B,\n"
        "             C](b : nat, x1 : phrase[A, B, C],\n"
        "                 st : opt_state[A, B, C]) : Option[opt_state[A, B, C]] = {\n"
        "  stepCount += 1L\n"
        "  opt_run0[A, B, C](b, x1, st)\n"
        "}\n\n"
        "def opt_run0[A : equal, B,\n"
        "             C](b : nat, x1 : phrase[A, B, C],\n"
        "                 st : opt_state[A, B, C]) : Option[opt_state[A, B, C]]\n"
        "  =\n")
    text = replace_once(text, run_header, run_wrapper, "opt_run header")

    loop_header = (
        "def opt_loop[A : equal, B,\n"
        "              C](n : nat, r : loop_rank[A], g : (A => Option[B]) => Boolean,\n"
        "                  body : (opt_state[A, B, C]) => Option[opt_state[A, B, C]],\n"
        "                  st : opt_state[A, B, C]) : Option[opt_state[A, B, C]]\n"
        "  =\n")
    loop_wrapper = (
        "def opt_loop[A : equal, B,\n"
        "              C](n : nat, r : loop_rank[A], g : (A => Option[B]) => Boolean,\n"
        "                  body : (opt_state[A, B, C]) => Option[opt_state[A, B, C]],\n"
        "                  st : opt_state[A, B, C]) : Option[opt_state[A, B, C]] = {\n"
        "  stepCount += 1L\n"
        "  opt_loop0[A, B, C](n, r, g, body, st)\n"
        "}\n\n"
        "def opt_loop0[A : equal, B,\n"
        "              C](n : nat, r : loop_rank[A], g : (A => Option[B]) => Boolean,\n"
        "                  body : (opt_state[A, B, C]) => Option[opt_state[A, B, C]],\n"
        "                  st : opt_state[A, B, C]) : Option[opt_state[A, B, C]]\n"
        "  =\n")
    text = replace_once(text, loop_header, loop_wrapper, "opt_loop header")

    footer = "} /* object CommonMark */\n"
    helper = """} /* object CommonMarkCounted */

object CommonMarkStats {
  import CommonMarkCounted._

  def convertStats(xs: List[scalar]): (List[scalar], scala.Long, scala.math.BigInt) = {
    stepCount = 0L
    val cap = minus_nat(times_nat(cm_factor,
      plus_nat(size_list[scalar](xs), one_nat)), nat_of_integer(scala.math.BigInt(2)))
    val init = opt_of_lanes[sum[page_lane, bk_lane], sum[page_cell, bk_cell]](
      List((Inr[bk_lane, page_lane](BkLine()),
        map[scalar, sum[page_cell, bk_cell]](((c: scalar) =>
          Inr[bk_cell, page_cell](BkChar(c))), xs))))
    val res = optimized_evaluate[sum[page_lane, bk_lane], sum[page_cell, bk_cell], scalar](
      cap, markdown_program, init).getOrElse(
        throw new IllegalStateException("the grammar has no derivation"))
    val y = res._1
    val peak = integer_of_nat(res._2._2)
    (y, stepCount, peak)
  }
}
"""
    text = replace_once(text, footer, helper, "object footer")
    OUT.parent.mkdir(parents=True, exist_ok=True)
    if not OUT.exists() or OUT.read_text(encoding="utf-8") != text:
        OUT.write_text(text, encoding="utf-8")
    print(OUT)
    print("sha256", hashlib.sha256(OUT.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
