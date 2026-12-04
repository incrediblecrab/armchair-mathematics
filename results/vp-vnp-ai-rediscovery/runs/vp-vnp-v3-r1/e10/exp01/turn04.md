```lean
namespace LBTrace

def ValueGate {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (U : Submodule K A) (v : ℕ → A) (t : ℕ) : Prop :=
  v t ∈ U ∨ (∃ i < t, ∃ j < t, v t = v i + v j) ∨
    (∃ i < t, ∃ j < t, v t = v i * v j)

def TangentGate {A I : Type} [CommRing A]
    (v : ℕ → A) (w : ℕ → I → A) (t : ℕ) : Prop :=
  (∀ u, w t u = 0 ∨ w t u = 1) ∨
    (∃ i < t, ∃ j < t, ∀ u, w t u = w i u + w j u) ∨
    (∃ i < t, ∃ j < t, ∀ u, w t u = v j * w i u + v i * w j u)

theorem differentialTrace {K A J I : Type} [Field K] [CommRing A] [Algebra K A]
    {f : MvPolynomial J K} {s : ℕ} (hf : Computes f s)
    (E : J → A) (d : I → J) (U : Submodule K A)
    (hOne : (1 : A) ∈ U) (hVar : ∀ j, E j ∈ U) :
    ∃ (v : ℕ → A) (w : ℕ → I → A) (o : ℕ), o < s ∧
      (∀ t < s, ValueGate U v t ∧ TangentGate v w t) ∧
      ∀ u, w o u = aeval E (pderiv (d u) f) := by
  classical
  obtain ⟨l, hl, o, ho, hout⟩ := hf
  let v (i : ℕ) : A := aeval E (l i)
  let w (i : ℕ) (u : I) : A := aeval E (pderiv (d u) (l i))
  have hC (a : K) : algebraMap K A a ∈ U := by
    simpa only [Algebra.smul_def, mul_one] using U.smul_mem a hOne
  refine ⟨v, w, o, ho, ?_, fun u => by simp only [w, hout]⟩
  intro t ht
  rcases hl t ht with ⟨j, hx⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hp⟩
  · refine ⟨Or.inl (by simpa only [v, hx, aeval_X] using hVar j), Or.inl ?_⟩
    intro u
    by_cases h : j = d u
    · right
      simp [w, hx, h, pderiv_X]
    · left
      simp [w, hx, pderiv_X, Pi.single_eq_of_ne h]
  · refine ⟨Or.inl (by simpa only [v, ha, aeval_C] using hC a), Or.inl ?_⟩
    exact fun u => Or.inl (by simp [w, ha, pderiv_C])
  · constructor
    · exact Or.inr (Or.inl ⟨i, hi, j, hj, by simp only [v, ha, map_add]⟩)
    · exact Or.inr (Or.inl ⟨i, hi, j, hj, fun u => by simp only [w, ha, map_add]⟩)
  · constructor
    · exact Or.inr (Or.inr ⟨i, hi, j, hj, by simp only [v, hp, map_mul]⟩)
    · refine Or.inr (Or.inr ⟨i, hi, j, hj, fun u => ?_⟩)
      simp only [w, v, hp, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      exact add_comm _ _

noncomputable def zeroY {K J I : Type} [Field K] :
    MvPolynomial (J ⊕ I) K →ₐ[K] MvPolynomial J K :=
  aeval (Sum.elim X fun _ => 0)

theorem readDerivative {K J I : Type} [Field K] [Fintype I]
    (g : I → MvPolynomial (J ⊕ I) K) (u : I) :
    zeroY (pderiv (Sum.inr u) (∑ i, X (Sum.inr i) * g i)) = zeroY (g u) := by
  classical
  have term (i : I) : zeroY (pderiv (Sum.inr u) (X (Sum.inr i) * g i)) =
      if i = u then zeroY (g u) else 0 := by
    by_cases h : i = u
    · subst i
      simp [zeroY, Derivation.leibniz, smul_eq_mul, pderiv_X]
    · have h' : (Sum.inr i : J ⊕ I) ≠ Sum.inr u := fun e => h (Sum.inr.inj e)
      simp [zeroY, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_of_ne h', h]
  calc
    _ = ∑ i, zeroY (pderiv (Sum.inr u) (X (Sum.inr i) * g i)) := by
      simp only [map_sum]
    _ = ∑ i : I, (if i = u then zeroY (g u) else 0) :=
      Finset.sum_congr rfl fun i _ => term i
    _ = _ := by simp

theorem readPowers {K I : Type} [Field K] [Fintype I] (n : ℕ) (u : I) :
    zeroY (pderiv (Sum.inr u)
      (∑ i : I, X (Sum.inr i) * (X (Sum.inl i) : MvPolynomial (I ⊕ I) K)^n)) =
      (X u : MvPolynomial I K)^n := by
  simpa [zeroY] using readDerivative
    (fun i : I => (X (Sum.inl i) : MvPolynomial (I ⊕ I) K)^n) u

end LBTrace
```
