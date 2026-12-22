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

session Grammar in "theories/grammar" = Base +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Input

session Markdown in "theories/markdown" = Grammar +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Markdown

session Tape in "theories/tape" = Grammar +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Resources Squaring

session Correspondence in "theories/match" = Base +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Spec Convert
  theories Equivalence

session HTML in "theories/proof/html" = Markdown +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories Token Start

session Cuts in "theories/proof/cuts" = Markdown +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories Head Closing Dest Probe

session Lexing in "theories/proof/lexing" = Cuts +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions HTML Convert Correspondence
  theories Budget Scanning

session Frames in "theories/proof/frames" = Lexing +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Spec Convert HTML
  theories Turns

session Blocks in "theories/proof/blocks" = Frames +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories Packing Pass

session Inlines in "theories/proof/inlines" = Frames +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories Space_Bound Parsing

session Pages in "theories/proof/pages" = Blocks +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Inlines
  theories Assembly

session CommonMark in "theories" = Pages +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Spec Convert Correspondence Tape
  directories proof
  theories Agreement Audit Examples Scala_Export
  export_files (in "../generated") [1] "*:code/**"

session CommonMark_Lower_Bounds in "theories/lower" = Convert +
  options [document = false, threads = 2, quick_and_dirty = false, skip_proofs = false]
  sessions Tape
  directories witness language tape
  theories Lower_Bounds
