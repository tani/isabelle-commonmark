session CM_Syntax in "theories/commonmark/unicode" = RTG +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions "HOL-Library"
  directories "../syntax"
  theories Vocabulary

session Spec in "theories/commonmark/specification" = CM_Syntax +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Specification

session Convert in "theories/commonmark/implementation" = CM_Syntax +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Converter

session Markdown in "theories/commonmark/grammar" = CM_Syntax +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Markdown

session Correspondence in "theories/commonmark/correctness/correspondence" = CM_Syntax +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Spec Convert
  theories Equivalence

session HTML in "theories/commonmark/correctness/html" = Markdown +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories Token Start

session Cuts in "theories/commonmark/correctness/cuts" = Markdown +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories Head Closing Dest Probe

session Lexing in "theories/commonmark/correctness/lexing" = Cuts +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions HTML Convert Correspondence
  theories Budget Scanning

session Frames in "theories/commonmark/correctness/frames" = Lexing +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Spec Convert HTML
  theories Turns

session Blocks in "theories/commonmark/correctness/blocks" = Frames +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories Packing Pass

session Inlines in "theories/commonmark/correctness/inlines" = Frames +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories Space_Bound Parsing

session Pages in "theories/commonmark/correctness/pages" = Blocks +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Inlines
  theories Assembly

session CommonMark in "theories/commonmark" = Pages +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Spec Convert Correspondence
  directories correctness
  theories CommonMark Examples

session CommonMark_Upper in "theories/commonmark/complexity/upper" = CommonMark +
  options [document = false, quick_and_dirty = false, skip_proofs = false]
  theories Upper_Bounds

session CommonMark_Lower in "theories/commonmark/complexity/lower" = CommonMark +
  options [document = false, threads = 2, quick_and_dirty = false, skip_proofs = false]
  directories witnesses language tape
  theories Lower_Bounds

session CommonMark_Classification in "theories/commonmark/complexity/classification" = CommonMark_Lower +
  options [document = false, quick_and_dirty = false, skip_proofs = false]
  sessions CommonMark_Upper RTG_Examples
  theories Classification Audit

session CommonMark_Export in "theories/commonmark/export" = CommonMark +
  options [document = false, quick_and_dirty = false, skip_proofs = false]
  theories Scala_Export
  export_files (in "../../../generated") [1] "*:code/**"
