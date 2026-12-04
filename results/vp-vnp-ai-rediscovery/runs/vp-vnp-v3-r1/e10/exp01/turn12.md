```lean
namespace LBRoots

theorem unity {K : Type} [Field K] [IsAlgClosed K] (d : ℕ) (hd : (d : K) ≠ 0) :
    ∃ T : Finset K, T.card = d ∧ ∀ a ∈ T, a ^ d = 1 := by
  classical
  let f : Polynomial K := Polynomial.X ^ d - Polynomial.C 1
  have hdeg : f.natDegree = d := Polynomial.natDegree_X_pow_sub_C 1
  have hd' : d ≠ 0 := by
    intro h
    exact hd (by simp [h])
  have hf : f ≠ 0 := by
    intro h
    exact hd' (by simpa [h] using hdeg.symm)
  have hs : f.Separable := Polynomial.separable_X_pow_sub_C _ hd one_ne_zero
  have hnodup : f.roots.Nodup := by exact?
  refine ⟨f.roots.toFinset, ?_, ?_⟩
  · calc
      f.roots.toFinset.card = f.roots.card := by exact?
      _ = f.natDegree := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
      _ = d := hdeg
  · intro a ha
    have hh := (Polynomial.mem_roots hf).mp (Multiset.mem_toFinset.mp ha)
    change Polynomial.eval a f = 0 at hh
    simpa [f, sub_eq_zero] using hh

theorem scalarFiber {K : Type} [Field K] [IsAlgClosed K] (n : ℕ) (hn : 2 ≤ n) :
    ∃ (T : Finset K) (μ b : K), T.card = n ∧
      (∀ a ∈ T, a ^ n = μ * a + b) ∧
      ∀ a ∈ T, (n : K) * a ^ (n-1) - μ ≠ 0 := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hd0 : n-1 ≠ 0 := by omega
  have hstep : n-1+1 = n := by omega
  by_cases hc : (n : K) = 0
  · have hdc : ((n-1 : ℕ) : K) ≠ 0 := by
      have hh : ((n-1 : ℕ) : K) + 1 = 0 := calc
        _ = ((n-1+1 : ℕ) : K) := by push_cast; rfl
        _ = 0 := by rwa [hstep]
      intro h
      simpa [h] using hh
    obtain ⟨T, ht, hroot⟩ := unity (K := K) (n-1) hdc
    have hz : (0 : K) ∉ T := by
      intro h
      simpa [zero_pow hd0] using hroot 0 h
    refine ⟨insert 0 T, 1, 0, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hz, ht, hstep]
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp [zero_pow hn0]
      · calc
          a ^ n = a ^ (n-1) * a := by rw [← pow_succ, hstep]
          _ = 1 * a + 0 := by rw [hroot a ha, add_zero]
    · intro a _
      simp [hc]
  · obtain ⟨T, ht, hroot⟩ := unity (K := K) n hc
    refine ⟨T, 0, 1, ht, fun a ha => by simpa using hroot a ha, ?_⟩
    intro a ha
    have hne : a ≠ 0 := by
      intro hz
      simpa [hz, zero_pow hn0] using hroot a ha
    simpa only [sub_zero] using mul_ne_zero hc (pow_ne_zero (n-1) hne)

theorem gridBound {K I : Type} [Field K] [IsAlgClosed K] [Fintype I] {q k : ℕ}
    (hk : 1 ≤ k)
    (bound : ∀ (S : Type) [Fintype S] (x : S → I → K), Function.Injective x →
      ∀ μ b : K, (∀ p i, x p i ^ (2^k) = μ * x p i + b) →
      (∀ p i, ((2^k : ℕ) : K) * x p i ^ (2^k-1) - μ ≠ 0) →
      Fintype.card S ≤ 2 ^ q) :
    Fintype.card I * k ≤ q := by
  classical
  have hn : 2 ≤ 2^k := calc
    2 = 2^1 := by decide
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  obtain ⟨T, μ, b, ht, he, hs⟩ := scalarFiber (K := K) (2^k) hn
  let x (p : I → ↥T) (i : I) : K := (p i).val
  have hi : Function.Injective x := fun p t h => funext fun i => Subtype.ext (congrFun h i)
  have hh := bound (I → ↥T) x hi μ b (fun p i => he _ (p i).property)
    (fun p i => hs _ (p i).property)
  have hpow : (2 : ℕ) ^ (k * Fintype.card I) ≤ 2^q := by
    simpa only [Fintype.card_fun, Fintype.card_coe, ht, pow_mul] using hh
  rw [Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

end LBRoots
```
