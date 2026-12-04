```lean
namespace SixLND

variable {B Q : Type} [CommRing B] [Algebra ℂ B] [CommRing Q] [Algebra ℂ Q]

def jet (D : Derivation ℂ B B) (k : ℕ) : B →ₗ[ℂ] B := D.toLinearMap ^ k

theorem jet_step (D : Derivation ℂ B B) (k : ℕ) (p : B) :
    jet D (k+1) p = jet D k (D p) := by
  unfold jet
  rw [pow_succ]
  rfl

theorem jet_pad (D : Derivation ℂ B B) {k : ℕ} {p : B}
    (h : jet D k p = 0) (m : ℕ) : jet D (m+k) p = 0 := by
  change (D.toLinearMap ^ (m+k)) p = 0
  rw [pow_add]
  change jet D m (jet D k p) = 0
  rw [h, map_zero]

theorem jet_mul_zero (D : Derivation ℂ B B) (m n : ℕ) (p q : B)
    (hp : jet D m p = 0) (hq : jet D n q = 0) :
    jet D (m+n) (p*q) = 0 := by
  induction m generalizing n p q with
  | zero =>
    change p = 0 at hp
    simp [hp]
  | succ m ih =>
    induction n generalizing p q with
    | zero =>
      change q = 0 at hq
      simp [hq]
    | succ n jh =>
      have hp' : jet D m (D p) = 0 := (jet_step D m p).symm.trans hp
      have hq' : jet D n (D q) = 0 := (jet_step D n q).symm.trans hq
      have e₁ := ih (n+1) (D p) q hp' hq
      have e₂ := jh p (D q) hp hq'
      rw [show (m+1)+(n+1) = ((m+1)+n)+1 by omega, jet_step,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, e₂,
        mul_comm q (D p), show (m+1)+n = m+(n+1) by omega, e₁, add_zero]

def dies (D : Derivation ℂ B B) (p : B) : Prop := ∃ k, jet D k p = 0

def nilAlg (D : Derivation ℂ B B) : Subalgebra ℂ B where
  carrier := {p | dies D p}
  add_mem' := by
    rintro p q ⟨k, hk⟩ ⟨m, hm⟩
    refine ⟨m+k, ?_⟩
    rw [map_add, jet_pad D hk m, Nat.add_comm m k, jet_pad D hm k, add_zero]
  mul_mem' := by
    rintro p q ⟨k, hk⟩ ⟨m, hm⟩
    exact ⟨k+m, jet_mul_zero D k m p q hk hm⟩
  algebraMap_mem' := by
    intro c
    refine ⟨1, ?_⟩
    change (D.toLinearMap ^ 1) _ = 0
    rw [pow_one]
    exact D.map_algebraMap c

theorem nil_pre (D : Derivation ℂ B B) {p : B} (hp : D p ∈ nilAlg D) :
    p ∈ nilAlg D := by
  obtain ⟨k, hk⟩ := hp
  exact ⟨k+1, (jet_step D k p).trans hk⟩

theorem nil_fixed (D : Derivation ℂ B B) {p : B} (hp : D p = 0) :
    p ∈ nilAlg D := nil_pre D (hp ▸ (nilAlg D).zero_mem)

theorem nil_transfer (D d : Derivation ℂ B B) (k : B) (hk : D k = 0)
    (free : B → Prop) (hs : ∀ p, free p → free (d p))
    (hl : ∀ p, free p → D p = k * d p) (p : B) (hp : free p) (hn : dies d p) :
    p ∈ nilAlg D := by
  obtain ⟨m, hm⟩ := hn
  induction m generalizing p with
  | zero =>
    change p = 0 at hm
    simp [hm]
  | succ m ih =>
    apply nil_pre
    rw [hl p hp]
    exact (nilAlg D).mul_mem (nil_fixed D hk)
      (ih (d p) (hs p hp) ((jet_step d m p).symm.trans hm))

open MvPolynomial

theorem nil_all {ι : Type} (D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))
    (hX : ∀ i, X i ∈ nilAlg D) (p : MvPolynomial ι ℂ) : dies D p := by
  change p ∈ nilAlg D
  induction p using MvPolynomial.induction_on with
  | C c => exact (nilAlg D).algebraMap_mem c
  | add p q hp hq => exact (nilAlg D).add_mem hp hq
  | mul_X p i hp => exact (nilAlg D).mul_mem hp (hX i)

theorem descend (π : B →ₐ[ℂ] Q) (hπ : Function.Surjective π)
    (D : Derivation ℂ B B) (hker : ∀ p, π p = 0 → π (D p) = 0)
    (hnil : ∀ p, dies D p) :
    ∃ E : Derivation ℂ Q Q, (∀ p, E (π p) = π (D p)) ∧ ∀ q, dies E q := by
  classical
  let f := fun q => π (D ((hπ q).choose))
  have hf (p : B) : f (π p) = π (D p) := by
    have H := hker ((hπ (π p)).choose - p) (by rw [map_sub, (hπ (π p)).choose_spec, sub_self])
    simpa [f, map_sub, sub_eq_zero] using H
  let L : Q →ₗ[ℂ] Q :=
    { toFun := f
      map_add' := by
        intro q r
        obtain ⟨p, rfl⟩ := hπ q
        obtain ⟨s, rfl⟩ := hπ r
        rw [← map_add, hf, map_add, map_add, hf, hf]
      map_smul' := by
        intro c q
        obtain ⟨p, rfl⟩ := hπ q
        rw [← map_smul, hf, D.map_smul, map_smul, hf]
        rfl }
  let E : Derivation ℂ Q Q := Derivation.mk' L (by
    intro q r
    obtain ⟨p, rfl⟩ := hπ q
    obtain ⟨s, rfl⟩ := hπ r
    change f (π p * π s) = π p • f (π s) + π s • f (π p)
    rw [← map_mul, hf, Derivation.leibniz, hf, hf, map_add]
    simp [smul_eq_mul])
  refine ⟨E, hf, ?_⟩
  intro q
  obtain ⟨p, rfl⟩ := hπ q
  have he (k : ℕ) (v : B) : jet E k (π v) = π (jet D k v) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [jet_step, jet_step, show E (π v) = π (D v) from hf v, ih]
  obtain ⟨k, hk⟩ := hnil p
  exact ⟨k, by rw [he, hk, map_zero]⟩

theorem descend_principal (F : B) (D : Derivation ℂ B B)
    (hF : D F = 0) (hnil : ∀ p, dies D p) :
    let I : Ideal B := Ideal.span {F}
    let π := Ideal.Quotient.mkₐ ℂ I
    ∃ E : Derivation ℂ (B ⧸ I) (B ⧸ I),
      (∀ p, E (π p) = π (D p)) ∧ ∀ q, dies E q := by
  let I : Ideal B := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ ℂ I
  apply descend π Ideal.Quotient.mk_surjective D _ hnil
  intro p hp
  have hm : p ∈ Ideal.span {F} := Ideal.Quotient.eq_zero_iff_mem.mp hp
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hm
  have hz : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton F))
  simp [Derivation.leibniz, smul_eq_mul, hF, hz]

end SixLND

namespace SixFields
open MvPolynomial SixLND
noncomputable section

abbrev S := MvPolynomial (Fin 7) ℂ
abbrev v (i : Fin 7) : S := X i

def a : S := v 0 * v 2 - v 1 * v 1
def b : S := v 0 * v 3 * v 3 - (v 1 + v 1) * v 2 * v 3 + v 2 * v 2 * v 2
def r : S := v 0 * v 3 - v 1 * v 2
def F : S := a * v 5 + b * v 6 - v 4 - r * v 4 * v 4

inductive Move
  | dt | dv | dh | lower | upper | cross

def axis : Move → Fin 7
  | .cross => 6
  | _ => 5

def den : Move → S
  | .cross => b
  | _ => a

def speed : Move → Fin 7 → S
  | .dt    => ![0, 0, 0, 0, 1, 0, 0]
  | .dv    => ![0, 0, 0, 0, 0, 0, 1]
  | .dh    => ![0, 0, 0, 1, 0, 0, 0]
  | .lower => ![0, v 0, v 1 + v 1, 0, 0, 0, 0]
  | .upper => ![v 1 + v 1, v 2, 0, 0, 0, 0, 0]
  | .cross => ![v 2 + v 2, v 3, 0, 0, 0, 0, 0]

def raw (m : Move) : Derivation ℂ S S := mkDerivation ℂ (speed m)

theorem raw_X (m : Move) (j : Fin 7) : raw m (X j) = speed m j :=
  mkDerivation_X _ _ _

theorem raw_den (m : Move) : raw m (den m) = 0 := by
  cases m <;>
    simp [den, a, b, v, Derivation.leibniz, smul_eq_mul, raw_X, speed] <;> ring

theorem partial_den (m : Move) : pderiv (axis m) (den m) = 0 := by
  cases m <;>
    norm_num [axis, den, a, b, v, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply]

theorem partial_F (m : Move) : pderiv (axis m) F = den m := by
  cases m <;>
    norm_num [axis, den, F, a, b, r, v, Derivation.leibniz, smul_eq_mul,
      pderiv_X, Pi.single_apply]

theorem speed_free (m : Move) (j : Fin 7) : pderiv (axis m) (speed m j) = 0 := by
  cases m <;> fin_cases j <;> norm_num [axis, speed, v, pderiv_X, Pi.single_apply]

theorem raw_axis (m : Move) : raw m (X (axis m)) = 0 := by
  rw [raw_X]
  cases m <;> rfl

theorem partial_raw (m : Move) (p : S) :
    pderiv (axis m) (raw m p) = raw m (pderiv (axis m) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc (D : Derivation ℂ S S) : D (C c) = 0 := D.map_algebraMap c
    simp only [hc, map_zero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have hj : pderiv (axis m) (raw m (X j)) = raw m (pderiv (axis m) (X j)) := by
      rw [raw_X, speed_free, pderiv_X]
      by_cases he : j = axis m <;> simp [he, eq_comm]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hp, hj]
    ring

def lift (m : Move) : Derivation ℂ S S :=
  den m • raw m - raw m F • pderiv (axis m)

theorem lift_apply (m : Move) (p : S) :
    lift m p = den m * raw m p - raw m F * pderiv (axis m) p := rfl

theorem lift_F (m : Move) : lift m F = 0 := by
  rw [lift_apply, partial_F]
  ring

theorem lift_den (m : Move) : lift m (den m) = 0 := by
  simp [lift_apply, raw_den, partial_den]

theorem lift_axis (m : Move) : lift m (X (axis m)) = -raw m F := by
  simp [lift_apply, raw_axis, pderiv_X]

theorem axis_speed_free (m : Move) : pderiv (axis m) (raw m F) = 0 := by
  rw [partial_raw, partial_F, raw_den]

theorem raw_nil (m : Move) (p : S) : dies (raw m) p := by
  apply nil_all
  intro i
  refine ⟨3, ?_⟩
  change raw m (raw m (raw m (X i))) = 0
  cases m <;> fin_cases i <;> simp [raw_X, speed, v]

theorem free_nil (m : Move) (p : S) (hp : pderiv (axis m) p = 0) :
    p ∈ nilAlg (lift m) := by
  apply nil_transfer (lift m) (raw m) (den m) (lift_den m)
    (fun q => pderiv (axis m) q = 0) _ _ p hp (raw_nil m p)
  · intro q hq
    simpa [partial_raw, hq]
  · intro q hq
    simp [lift_apply, hq]

theorem lift_nil (m : Move) (p : S) : dies (lift m) p := by
  apply nil_all
  intro i
  by_cases hi : i = axis m
  · subst i
    apply nil_pre
    rw [lift_axis]
    exact (nilAlg (lift m)).neg_mem (free_nil m _ (axis_speed_free m))
  · apply free_nil
    simp [pderiv_X, Pi.single_apply, hi, Ne.symm hi]

abbrev I : Ideal S := Ideal.span {F}
abbrev A := S ⧸ I
abbrev π : S →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I

theorem six_lnds :
    ∃ E : Move → Derivation ℂ A A,
      (∀ m p, E m (π p) = π (lift m p)) ∧ ∀ m q, dies (E m) q := by
  choose E hE hn using fun m => descend_principal F (lift m) (lift_F m) (lift_nil m)
  exact ⟨E, hE, hn⟩

end
end SixFields
```
