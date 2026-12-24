import java.io.{DataInputStream, FileInputStream}
import java.lang.management.ManagementFactory
import java.nio.charset.StandardCharsets.UTF_8

/** Timing harness for the unmodified exported converter. Input files use
  * repeated big-endian 32-bit length prefixes followed by UTF-8 bytes. */
object TimingDriver {
  import CommonMark._

  private def decode(bs: Array[Byte]): List[scalar] =
    decode_utf16(new String(bs, UTF_8).iterator.map(c => nat_of_integer(BigInt(c.toInt))).toList)

  private def readDocs(path: String): List[List[scalar]] = {
    val in = new DataInputStream(new FileInputStream(path))
    try {
      val n = in.readInt()
      (0 until n).map { _ =>
        val len = in.readInt()
        val buf = new Array[Byte](len)
        in.readFully(buf)
        decode(buf)
      }.toList
    } finally in.close()
  }

  def main(args: Array[String]): Unit = {
    if (args.nonEmpty && args(0) == "--startup") {
      val _ = convert(Nil)
      return
    }
    val path = args(0)
    val repeats = if (args.length > 1) args(1).toInt else 5
    val docs = readDocs(path)
    val bean = ManagementFactory.getThreadMXBean
    // Warm up once without reporting.
    docs.foreach(xs => convert(xs))
    for (r <- 0 until repeats) {
      val c0 = bean.getCurrentThreadCpuTime
      val w0 = System.nanoTime
      var sink = 0L
      docs.foreach { xs =>
        val y = convert(xs)
        sink += y.length
      }
      val w1 = System.nanoTime
      val c1 = bean.getCurrentThreadCpuTime
      if (sink < 0) throw new IllegalStateException("unreachable")
      println(s"$r,${c1 - c0},${w1 - w0}")
    }
    System.out.flush()
  }
}
