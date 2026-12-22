session Base in "theories/base" = HOL +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions "HOL-Library"
  theories Vocabulary Core

session Spec in "theories/spec" = Base +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Specification

session Convert in "theories/convert" = Base +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Converter

session Tape in "theories/tape" = Base +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Tape Render_Run Time

session Correspondence in "theories/match" = Base +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Spec Convert
  theories Converter_Agreement

session CommonMark in "theories" = Tape +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Spec Convert Correspondence
  directories proof
  theories Agreement Examples Scala_Export
  export_files (in "../generated") [1] "*:code/**"
