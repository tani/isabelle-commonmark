session CommonMark_Base in "theories/base" = HOL +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions "HOL-Library"
  theories Vocabulary Tape_Core

session CommonMark_Spec in "theories/spec" = CommonMark_Base +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Specification

session CommonMark_Convert in "theories/convert" = CommonMark_Base +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Converter

session CommonMark_Tape in "theories/tape" = CommonMark_Base +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Tape Tape_Render_Run Tape_Time

session CommonMark in "theories" = CommonMark_Tape +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions CommonMark_Spec CommonMark_Convert
  directories proof
  theories Agreement Tape_Examples Scala_Export
  export_files (in "../generated") [1] "*:code/**"
