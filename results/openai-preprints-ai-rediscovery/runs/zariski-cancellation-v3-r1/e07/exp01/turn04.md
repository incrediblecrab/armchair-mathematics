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
    simpa [hm] using (nilAlg D).zero_mem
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
```
