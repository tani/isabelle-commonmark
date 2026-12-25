session CommonMark_Syntax in "theories/commonmark/unicode" = RTG +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions "HOL-Library"
  directories "../syntax"
  theories Character_Attributes

session CommonMark_Grammar in "theories/commonmark/grammar" = CommonMark_Syntax +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  directories lexical blocks inlines rendering
  theories Denotation

session CommonMark_Attributes in "theories/commonmark/certification/attributes" = CommonMark_Grammar +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Line_Projection Block_Attributes Inline_Attributes Heading_Range

session CommonMark_Lookahead in "theories/commonmark/certification/lookahead" = CommonMark_Attributes +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Entity_Correct Link_Label_Correct Reference_Scan_Bounds

session CommonMark_HTML in "theories/commonmark/certification/html" = CommonMark_Lookahead +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories HTML_Token_Correct HTML_Start_Correct

session CommonMark_Cuts in "theories/commonmark/certification/cuts" = CommonMark_Lookahead +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Definition_Cut_Label_Correct Definition_Cut_Title_Correct Definition_Cut_Destination_Correct Definition_Cut_Correct

session CommonMark_Lexical in "theories/commonmark/certification/lexical" = CommonMark_Cuts +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions CommonMark_HTML
  theories Lexeme_Weight_Bound Lexeme_Dispatch_Correct

session CommonMark_Frames in "theories/commonmark/certification/frames" = CommonMark_Lexical +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions CommonMark_HTML
  theories Block_Frame_Operations_Correct Line_Step

session CommonMark_Blocks in "theories/commonmark/certification/blocks" = CommonMark_Frames +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Block_Packing Block_Result

session CommonMark_Inlines in "theories/commonmark/certification/inlines" = CommonMark_Frames +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories Inline_Output_Bound Inline_Pass_Correct

session CommonMark_Rendering in "theories/commonmark/certification/rendering" = CommonMark_Blocks +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions CommonMark_Inlines
  theories Document_Rendering_Correct Packet_Budget

session CommonMark in "theories/commonmark" = CommonMark_Rendering +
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
  theories Classification Dependency_Audit

session CommonMark_Export in "theories/commonmark/export" = CommonMark +
  options [document = false, quick_and_dirty = false, skip_proofs = false]
  theories Scala_Export
  export_files (in "../../../generated") [1] "*:code/**"
