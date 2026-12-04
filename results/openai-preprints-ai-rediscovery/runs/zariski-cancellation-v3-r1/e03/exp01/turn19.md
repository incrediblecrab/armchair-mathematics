```lean
open MvPolynomial

private theorem gradient_predecessor {σ B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (f : MvPolynomial σ B) (d : σ →₀ ℕ) (hd : d ∈ f.support)
    (i : σ) (hi : d i ≠ 0) :
    ∃ m : σ →₀ ℕ, m ∈ (pderiv i f).support ∧
      (m.sum fun _ k => k) + 1 = (d.sum fun _ k => k) := by
  classical
  let m := d - Finsupp.single i 1
  have he : m + Finsupp.single i 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  refine ⟨m, mem_support_iff.mpr ?_, ?_⟩
  · rw [coeff_pderiv, he]
    intro hz
    apply mem_support_iff.mp hd
    calc
      f.coeff d = f.coeff d * (((m i : B) + 1) * u (m i)) := by
        rw [mul_comm ((m i : B) + 1), hu, mul_one]
      _ = 0 := by rw [← mul_assoc, hz, zero_mul]
  · have H := congrArg (fun t : σ →₀ ℕ => t.sum fun _ k => k) he
    simpa only [Finsupp.sum_add_index' (h := fun (_ : σ) (k : ℕ) => k)
      (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index
      (h := fun (_ : σ) (k : ℕ) => k) (by rfl)] using H

private theorem gradient_zero_degree {σ B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (f : MvPolynomial σ B) (hz : ∀ i, pderiv i f = 0) : f.totalDegree = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  change f.support.sup _ ≤ 0
  apply Finset.sup_le
  intro d hd
  have h0 : d = 0 := by
    apply Finsupp.ext
    intro i
    change d i = 0
    by_contra hi
    obtain ⟨m, hm, _⟩ := gradient_predecessor u hu f d hd i hi
    simpa [hz i] using hm
  simp [h0]

private theorem gradient_strict {σ B : Type*} [CommRing B]
    (i : σ) (f : MvPolynomial σ B) (hi : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  classical
  have ht (d : σ →₀ ℕ) (hd : d ∈ (pderiv i f).support) :
      (d.sum fun _ k => k) + 1 ≤ f.totalDegree := by
    have hc : f.coeff (d + Finsupp.single i 1) ≠ 0 := by
      intro hz
      exact mem_support_iff.mp hd (by rw [coeff_pderiv, hz, zero_mul])
    have H := le_totalDegree (mem_support_iff.mpr hc)
    simpa only [Finsupp.sum_add_index' (h := fun (_ : σ) (m : ℕ) => m)
      (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index
      (h := fun (_ : σ) (m : ℕ) => m) (by rfl)] using H
  cases hN : f.totalDegree with
  | zero =>
    exfalso
    apply hi
    ext d
    by_contra hn
    have hc : (pderiv i f).coeff d ≠ 0 := by simpa using hn
    have := ht d (mem_support_iff.mpr hc)
    omega
  | succ k =>
    apply Nat.lt_succ_of_le
    change (pderiv i f).support.sup _ ≤ k
    exact Finset.sup_le fun d hd => by have := ht d hd; omega

theorem plane_degree_from_gradient {B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (f : MvPolynomial (Fin 2) B) (hn : pderiv 0 f ≠ 0 ∨ pderiv 1 f ≠ 0) :
    f.totalDegree = max (pderiv 0 f).totalDegree (pderiv 1 f).totalDegree + 1 := by
  classical
  have hpos : 0 < f.totalDegree := by
    rcases hn with h | h
    · exact lt_of_le_of_lt (Nat.zero_le _) (gradient_strict 0 f h)
    · exact lt_of_le_of_lt (Nat.zero_le _) (gradient_strict 1 f h)
  apply le_antisymm
  · change f.support.sup _ ≤ _
    apply Finset.sup_le
    intro d hd
    by_cases hz : d = 0
    · simp [hz]
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! h
      exact hz (Finsupp.ext h)
    obtain ⟨m, hm, he⟩ := gradient_predecessor u hu f d hd i hi
    have H := le_totalDegree hm
    have L : (pderiv i f).totalDegree ≤
        max (pderiv 0 f).totalDegree (pderiv 1 f).totalDegree := by
      fin_cases i
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
    omega
  · have lt (i : Fin 2) : (pderiv i f).totalDegree < f.totalDegree := by
      by_cases hi : pderiv i f = 0
      · simpa [hi] using hpos
      · exact gradient_strict i f hi
    have H := lt 0
    have L := lt 1
    omega

private theorem gradient_factor_degree {B : Type*} [CommRing B] [IsDomain B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (f h g : MvPolynomial (Fin 2) B) (hg : g ≠ 0)
    (hn : pderiv 0 h ≠ 0 ∨ pderiv 1 h ≠ 0)
    (hf : ∀ i, pderiv i f = pderiv i h * g) :
    f.totalDegree = h.totalDegree + g.totalDegree := by
  have nz (i : Fin 2) (hi : pderiv i h ≠ 0) : pderiv i f ≠ 0 := by
    rw [hf]
    exact mul_ne_zero hi hg
  have eqd (i : Fin 2) (hi : pderiv i h ≠ 0) :
      (pderiv i f).totalDegree = (pderiv i h).totalDegree + g.totalDegree := by
    rw [hf, totalDegree_mul_of_isDomain hi hg]
  have df := plane_degree_from_gradient u hu f (hn.imp (nz 0) (nz 1))
  have dh := plane_degree_from_gradient u hu h hn
  by_cases h0 : pderiv 0 h = 0
  · have h1 := hn.resolve_left (fun H => H h0)
    have f0 : pderiv 0 f = 0 := by rw [hf, h0, zero_mul]
    simp [h0] at dh
    simp [f0, eqd 1 h1] at df
    omega
  · by_cases h1 : pderiv 1 h = 0
    · have f1 : pderiv 1 f = 0 := by rw [hf, h1, zero_mul]
      simp [h1] at dh
      simp [f1, eqd 0 h0] at df
      omega
    · have H := eqd 0 h0
      have L := eqd 1 h1
      omega

theorem hamiltonian_degree_divides_invariant_degree {B : Type*} [CommRing B] [IsDomain B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (p q s h : MvPolynomial (Fin 2) B)
    (hs : p * pderiv 0 s + q * pderiv 1 s = 1)
    (hx : pderiv 0 h = -q) (hy : pderiv 1 h = p)
    (f : MvPolynomial (Fin 2) B) (hf : p * pderiv 0 f + q * pderiv 1 f = 0) :
    h.totalDegree ∣ f.totalDegree := by
  have hn : pderiv 0 h ≠ 0 ∨ pderiv 1 h ≠ 0 := by
    by_cases hp : p = 0
    · left
      rw [hx]
      apply neg_ne_zero.mpr
      intro hq
      simp [hp, hq] at hs
    · exact Or.inr (hy ▸ hp)
  have dh := plane_degree_from_gradient u hu h hn
  have hdiv : pderiv 0 p + pderiv 1 q = 0 := by
    have H := pderiv_comm 0 1 h
    rw [hy, hx, map_neg] at H
    linear_combination H
  suffices H : ∀ (n : ℕ) (a : MvPolynomial (Fin 2) B), a.totalDegree = n →
      p * pderiv 0 a + q * pderiv 1 a = 0 → h.totalDegree ∣ a.totalDegree from H _ f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hDa
    let g := pderiv 0 s * pderiv 1 a - pderiv 1 s * pderiv 0 a
    have gx : pderiv 0 a = -q * g := by
      dsimp only [g]
      linear_combination (pderiv 0 s) * hDa - (pderiv 0 a) * hs
    have gy : pderiv 1 a = p * g := by
      dsimp only [g]
      linear_combination (pderiv 1 s) * hDa - (pderiv 1 a) * hs
    have hh (i : Fin 2) : pderiv i a = pderiv i h * g := by
      fin_cases i
      · change pderiv 0 a = pderiv 0 h * g
        rwa [hx]
      · change pderiv 1 a = pderiv 1 h * g
        rwa [hy]
    by_cases hg : g = 0
    · rw [gradient_zero_degree u hu a (fun i => by rw [hh, hg, mul_zero])]
      exact dvd_zero _
    have he := gradient_factor_degree u hu a h g hg hn hh
    have hDg : p * pderiv 0 g + q * pderiv 1 g = 0 := by
      have H := pderiv_comm 0 1 a
      rw [gy, gx, Derivation.leibniz, Derivation.leibniz, map_neg] at H
      simp only [smul_eq_mul] at H
      linear_combination H - g * hdiv
    have H := ih g.totalDegree (by omega) g rfl hDg
    rw [he]
    exact dvd_add (dvd_refl _) H
```
