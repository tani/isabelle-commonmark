session CM_Syntax in "theories/commonmark/unicode" = RTG +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions "HOL-Library"
  directories "../syntax"
  theories Vocabulary

session Markdown in "theories/commonmark/grammar" = CM_Syntax +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  directories lexical blocks inlines rendering
  theories Denotation

session CM_Attributes in "theories/commonmark/certification/attributes" = Markdown +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Line_Projection Block_Attributes Inline_Attributes Heading_Range

session CM_Local in "theories/commonmark/certification/local" = CM_Attributes +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Local_Entities Local_Labels Local_Reference

session HTML in "theories/commonmark/certification/html" = CM_Local +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Token Start

session Cuts in "theories/commonmark/certification/cuts" = CM_Local +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Head Closing Dest Probe

session Lexing in "theories/commonmark/certification/lexical" = Cuts +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions HTML
  theories Budget Scanning

session Frames in "theories/commonmark/certification/frames" = Lexing +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions HTML
  theories Turns Line_Step

session Blocks in "theories/commonmark/certification/blocks" = Frames +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Packing Block_Result

session Inlines in "theories/commonmark/certification/inlines" = Frames +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Space_Bound Parsing

session Pages in "theories/commonmark/certification/rendering" = Blocks +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Inlines
  theories Assembly Packet_Budget

session CommonMark in "theories/commonmark" = Pages +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions RTG_Trace
  directories certification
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
