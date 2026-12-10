import Mathlib

open PowerSeries

abbrev HardinA233197.Row := Fin 3 → Fin 8

def HardinA233197.rowLegal (c : HardinA233197.Row) : Prop :=
  (c 0 ≠ c 1 ∧ (c 0).val + (c 1).val ≠ 7) ∧
    (c 1 ≠ c 2 ∧ (c 1).val + (c 2).val ≠ 7)

def HardinA233197.bonds (c d : HardinA233197.Row) : Prop :=
  (∀ j : Fin 3, c j ≠ d j ∧ (c j).val + (d j).val ≠ 7) ∧
    (c 1 ≠ d 0 ∧ (c 1).val + (d 0).val ≠ 7) ∧
    (c 2 ≠ d 1 ∧ (c 2).val + (d 1).val ≠ 7)

def HardinA233197.prior {n : ℕ} (f : Fin n → HardinA233197.Row)
    (i : Fin n) (j : Fin 3) (d : Fin 8) : Prop :=
  ∃ r k, (r < i ∨ r = i ∧ k < j) ∧ f r k = d

def HardinA233197.normal {n : ℕ} (f : Fin n → HardinA233197.Row) : Prop :=
  ∀ i j,
    ((f i j = 2 ∨ f i j = 3 ∨ f i j = 4 ∨ f i j = 5 ∨ f i j = 6) →
      HardinA233197.prior f i j 1) ∧
    ((f i j = 3 ∨ f i j = 4 ∨ f i j = 5) →
      HardinA233197.prior f i j 2) ∧
    (f i j = 4 → HardinA233197.prior f i j 3)

def HardinA233197.legal {n : ℕ} (A : Fin n × Fin 3 → Fin 8) : Prop :=
  (∃ i : Fin n, i.val = 0 ∧ A (i, 0) = 0) ∧
    (∀ i, HardinA233197.rowLegal (fun j => A (i, j))) ∧
    (∀ (i : Fin n) (h : i.val + 1 < n),
      HardinA233197.bonds (fun j => A (i, j))
        (fun j => A (⟨i.val + 1, h⟩, j))) ∧
    HardinA233197.normal (fun i j => A (i, j))

noncomputable def HardinA233197.count (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun A : Fin n × Fin 3 → Fin 8 =>
    HardinA233197.legal A)).card

def wishpool_target_prop : Prop :=
  (1 - 8 * X) * (1 - 56 * X + 512 * X ^ 2) *
    (PowerSeries.mk fun n => (HardinA233197.count n : ℤ)) =
      X * (3 - 156 * X + 2016 * X ^ 2 - 7168 * X ^ 3)
