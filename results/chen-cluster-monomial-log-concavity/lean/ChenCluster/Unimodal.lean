import ChenCluster.Unique

/-!
# Unimodality, in the papers' sense

Chen, arXiv:2610.09312v3, Definition 3.7 (page 9): "We call f unimodal if, for every nonzero
coordinate slice a = {a_q}_{q∈ℤ}, we can choose an integer q₀ such that
a_q ≤ a_{q+1} (q < q₀), a_q ≥ a_{q+1} (q ≥ q₀). Note that we choose q₀ after fixing the other
exponents. Thus, different slices may have different modes." The coordinate slice in direction j
through α is a_q = c_{α(q)}, with α(q) equal to α except in coordinate j, where it is q
(Definition 3.6). Chen, arXiv:2601.21496, (3.3) (page 8) states the same condition; read with one
mode per direction it is stronger, and the witnesses below fail it either way, since they fail
the per-slice form.
-/

namespace ChenCluster

open MvPolynomial

/-- Definition 3.7: every nonzero coordinate slice has a mode q₀. -/
def Unimodal {n : ℕ} (c : (Fin n → ℤ) →₀ ℤ) : Prop :=
  ∀ (α : Fin n → ℤ) (j : Fin n), (∃ q : ℤ, c (Function.update α j q) ≠ 0) →
    ∃ q₀ : ℤ, ∀ q : ℤ,
      (q < q₀ → c (Function.update α j q) ≤ c (Function.update α j (q + 1))) ∧
      (q₀ ≤ q → c (Function.update α j (q + 1)) ≤ c (Function.update α j q))

/-- A cluster monomial is unimodal if its Laurent expansion in the initial cluster is. -/
def LaurentUnimodal {n : ℕ} (M : Fn n) : Prop := ∀ c, IsLaurentExpansion M c → Unimodal c

/-- Conjecture 5.11(1) with unimodality in the sense of Definition 3.7. -/
def Conjecture511U : Prop := Conjecture511 (fun _ M => LaurentUnimodal M)

/-- A slice that strictly falls and then strictly rises has no mode. -/
theorem not_unimodal_of_dip {n : ℕ} (c : (Fin n → ℤ) →₀ ℤ) (α : Fin n → ℤ) (j : Fin n) (q : ℤ)
    (h0 : c (Function.update α j q) ≠ 0)
    (h1 : c (Function.update α j (q + 1)) < c (Function.update α j q))
    (h2 : c (Function.update α j (q + 1)) < c (Function.update α j (q + 1 + 1))) :
    ¬ Unimodal c := by
  intro hu
  obtain ⟨q₀, hq₀⟩ := hu α j ⟨q, h0⟩
  by_cases hq : q < q₀
  · exact absurd ((hq₀ q).1 hq) (not_le.mpr h1)
  · exact absurd ((hq₀ (q + 1)).2 (by omega)) (not_le.mpr h2)

theorem single_apply_update {n : ℕ} (e α : Fin n → ℤ) (j : Fin n) (q : ℤ)
    (he : ∃ q', e = Function.update α j q') :
    (Finsupp.single e (1 : ℤ)) (Function.update α j q) = if q = e j then 1 else 0 := by
  obtain ⟨q', rfl⟩ := he
  rw [Finsupp.single_apply]
  by_cases h : q = q'
  · subst h
    simp
  · rw [if_neg, if_neg]
    · simp [h]
    · intro h'
      exact h (by simpa using (congrFun h' j).symm)

/-- A single Laurent monomial is unimodal. -/
theorem unimodal_single {n : ℕ} (e : Fin n → ℤ) : Unimodal (Finsupp.single e (1 : ℤ)) := by
  intro α j ⟨q, hq⟩
  have he : ∃ q', e = Function.update α j q' := by
    refine ⟨q, ?_⟩
    by_contra h
    exact hq (by rw [Finsupp.single_apply, if_neg h])
  refine ⟨e j, fun q => ⟨fun hlt => ?_, fun hle => ?_⟩⟩
  · rw [single_apply_update e α j q he, single_apply_update e α j (q + 1) he, if_neg (by omega)]
    split_ifs <;> norm_num
  · rw [single_apply_update e α j q he, single_apply_update e α j (q + 1) he, if_neg (by omega)]
    split_ifs <;> norm_num

/-- A single Laurent monomial is log-concave. -/
theorem logConcave_single {n : ℕ} (e : Fin n → ℤ) : LogConcave (Finsupp.single e (1 : ℤ)) := by
  intro α j
  simp only [Finsupp.single_apply]
  by_cases h1 : e = α - Pi.single j 1
  · by_cases h2 : e = α + Pi.single j 1
    · exfalso
      have := congrFun (h1.symm.trans h2) j
      simp at this
      omega
    · rw [if_neg h2, mul_zero]
      exact mul_self_nonneg _
  · rw [if_neg h1, zero_mul]
    exact mul_self_nonneg _

end ChenCluster
