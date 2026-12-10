-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233197Strip

open D5.S3.Combinatorics.TraceAvoidingArrays

private theorem hardinA233197_count_eq (n : ℕ) :
    HardinA233197.count n = HardinA233197Strip.a n := by
  classical
  unfold HardinA233197.count HardinA233197Strip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro A
  simp [HardinA233197.legal, HardinA233197.normal, HardinA233197.prior,
    HardinA233197.rowLegal, HardinA233197.bonds,
    HardinA233196Strip.widthLegal, HardinA233196Strip.widthNormal,
    HardinA233196Strip.prior, HardinA233197Strip.rowLegal, HardinA233197Strip.bonds]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  simp_rw [hardinA233197_count_eq]
  exact HardinA233197Strip.result
