session CommonMark = HOL +
  options [document = false, threads = 1]
  sessions "HOL-Library"
  directories "theories/grammar" "theories/space"
  theories Word_Machine
  export_files (in "generated") [1] "*:code/**"

session CommonMark_LBT in "theories/machine" = CommonMark +
  options [document = false, threads = 1]
  theories Classical_CommonMark

session CommonMark_Local in "theories/proof" = CommonMark_LBT +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories CommonMark_Classical

session CommonMark_Grammar in "theories/lbatg" = CommonMark_Local +
  options [document = false, threads = 1, quick_and_dirty = false, skip_proofs = false]
  theories CommonMark_LBATG
  export_files (in "../../generated") [1] "*:code/**"
