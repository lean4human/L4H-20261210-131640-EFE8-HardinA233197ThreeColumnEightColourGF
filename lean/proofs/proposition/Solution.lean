-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233197Strip

open D5.S3.Combinatorics.TraceAvoidingArrays

private theorem hardinA233197_legal_iff {n : ℕ} (A : Fin n × Fin 3 → Fin 8) :
    HardinA233197.legal A ↔
      HardinA233196Strip.widthLegal HardinA233197Strip.rowLegal HardinA233197Strip.bonds A := by
  have normal_iff (f : Fin n → HardinA233197.Row) :
      HardinA233197.normal f ↔ HardinA233196Strip.widthNormal (false, false, false) f := by
    have emptySeen : ((false : Bool) = true) ↔ False := by decide
    simp only [HardinA233197.normal, HardinA233196Strip.widthNormal, Prod.fst, Prod.snd,
      emptySeen, false_or, HardinA233197.prior, HardinA233196Strip.prior]
  simp only [HardinA233197.legal, HardinA233196Strip.widthLegal,
    HardinA233197.rowLegal, HardinA233197Strip.rowLegal,
    HardinA233197.bonds, HardinA233197Strip.bonds, normal_iff]

private theorem hardinA233197_count_eq (n : ℕ) :
    HardinA233197.count n = HardinA233197Strip.a n := by
  classical
  unfold HardinA233197.count HardinA233197Strip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro A
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hardinA233197_legal_iff A

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  simp_rw [hardinA233197_count_eq]
  exact HardinA233197Strip.result
