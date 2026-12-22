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

session HTML in "theories/proof/html" = Tape +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories HTML_Token_Agreement HTML_Start_Agreement

session Cuts in "theories/proof/cuts" = Tape +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories Cut_Head_Agreement Cut_Closer_Agreement Cut_Dest_Agreement Cut_Agreement

session Lexing in "theories/proof/lexing" = Cuts +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions HTML Convert Correspondence
  theories Lex_Budget Lex_Agreement

session Frames in "theories/proof/frames" = Lexing +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Spec Convert HTML
  theories Frame_Turns_Agreement

session Blocks in "theories/proof/blocks" = Frames +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories Block_Packing Block_Pass

session Inlines in "theories/proof/inlines" = Frames +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Convert Correspondence
  theories Inline_Budget Inline_Agreement

session Pages in "theories/proof/pages" = Blocks +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Inlines
  theories Document_Agreement

session CommonMark in "theories" = Pages +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  sessions Spec Convert Correspondence
  directories proof
  theories Agreement Examples Scala_Export
  export_files (in "../generated") [1] "*:code/**"
