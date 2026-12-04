```lean
namespace Ascent
noncomputable section

variable {V W K L : Type} [Field K] [Field L]

theorem computes_project (ψ : MvPolynomial W K →+* MvPolynomial V L)
    (hx : ∀ w, (∃ v, ψ (X w) = X v) ∨ ∃ c, ψ (X w) = C c)
    (hc : ∀ a, ∃ c, ψ (C a) = C c)
    {p : MvPolynomial W K} {s : ℕ} (hp : Computes p s) : Computes (ψ p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => ψ (l i), ?_, k, hk, congrArg ψ hout⟩
  intro t ht
  rcases hl t ht with ⟨w, hw⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · rcases hx w with ⟨v, hv⟩ | ⟨c, hc'⟩
    · exact Or.inl ⟨v, (congrArg ψ hw).trans hv⟩
    · exact Or.inr (Or.inl ⟨c, (congrArg ψ hw).trans hc'⟩)
  · obtain ⟨c, hc'⟩ := hc a
    exact Or.inr (Or.inl ⟨c, (congrArg ψ ha).trans hc'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [he]⟩))

theorem projection_degree (h : K →+* L) (ρ : W → MvPolynomial V L)
    (hρ : ∀ w, (ρ w).totalDegree ≤ 1) (p : MvPolynomial W K) :
    (eval₂Hom (C.comp h) ρ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro d hd
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.comp_apply, totalDegree_C, zero_add]
  apply (totalDegree_finsetProd d.support _).trans
  calc
    _ ≤ ∑ v ∈ d.support, d v := by
      apply Finset.sum_le_sum
      intro v _
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d v) (hρ v))
    _ ≤ p.totalDegree := le_totalDegree hd

variable [Algebra K L] {s r : ℕ}

def specialize (θ : Fin s → L) : MvPolynomial (V ⊕ Fin s) K →+* MvPolynomial V L :=
  eval₂Hom (C.comp (algebraMap K L)) (Sum.elim X fun i => C (θ i))

theorem specialize_degree (θ : Fin s → L) (p : MvPolynomial (V ⊕ Fin s) K) :
    (specialize θ p).totalDegree ≤ p.totalDegree := by
  apply projection_degree
  rintro (v | i) <;> simp

theorem specialize_computes (θ : Fin s → L) {p : MvPolynomial (V ⊕ Fin s) K}
    {m : ℕ} (hp : Computes p m) : Computes (specialize θ p) m := by
  apply computes_project _ _ _ hp
  · rintro (v | i)
    · exact Or.inl ⟨v, by simp [specialize]⟩
    · exact Or.inr ⟨θ i, by simp [specialize]⟩
  · intro a
    exact ⟨algebraMap K L a, by simp [specialize]⟩

def slotCost (d : ℕ) := 1+(d+1)*2
def tapeCost (s d : ℕ) := s*((d+1)*slotCost d) + (1+(d+1))

theorem budget_envelope (m : ℕ) :
    m+m ≤ 8*(m+1)^3 ∧ max 1 (m*m) ≤ 8*(m+1)^3 ∧ tapeCost m m ≤ 8*(m+1)^3 := by
  refine ⟨?_, max_le ?_ ?_, ?_⟩ <;> dsimp only [tapeCost, slotCost] <;> ring_nf <;> omega

theorem succ_le_two_pow (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

theorem polynomial_envelope (a c k : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, c*(n^a+a+1)^k ≤ n^A+A := by
  let A := c*(a+2)^k + (c+(a+1)*k)
  refine ⟨A, fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · have hb (b : ℕ) : b+1 ≤ n^b :=
      (succ_le_two_pow b).trans (Nat.pow_le_pow_left hn b)
    have hm : n^a+a+1 ≤ n^(a+1) := calc
      _ ≤ n^a*2 := by have := hb a; omega
      _ ≤ n^a*n := Nat.mul_le_mul_left _ hn
      _ = _ := (pow_succ n a).symm
    have hc : c ≤ n^c := by have := hb c; omega
    calc
      _ ≤ n^c*(n^(a+1))^k := Nat.mul_le_mul hc (Nat.pow_le_pow_left hm k)
      _ = n^(c+(a+1)*k) := by rw [pow_add, pow_mul]
      _ ≤ n^A := Nat.pow_le_pow_right (by omega) (by dsimp [A]; omega)
      _ ≤ _ := Nat.le_add_right _ _
  · have hsmall : n^a ≤ 1 := by
      simpa using Nat.pow_le_pow_left (show n ≤ 1 by omega) a
    calc
      _ ≤ c*(a+2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ A := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_left _ _

end
end Ascent
```
