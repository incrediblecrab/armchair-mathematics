```lean
open scoped BigOperators

private structure MarkJet (n : ℕ) (f g : Polynomial ℝ) (r : ℝ) : Prop where
  bound : f.natDegree ≤ n
  top : f.coeff n = r
  axis : g = Polynomial.C r * Polynomial.X ^ n

private theorem markJet_const (r : ℝ) :
    MarkJet 0 (Polynomial.C r) (Polynomial.C r) r := by
  constructor <;> simp

private theorem markJet_mul {n m : ℕ} {f g h k : Polynomial ℝ} {a b : ℝ}
    (hf : MarkJet n f g a) (hh : MarkJet m h k b) :
    MarkJet (n + m) (f * h) (g * k) (a * b) := by
  have hdeg : (f * h).natDegree ≤ f.natDegree + h.natDegree :=
    Polynomial.natDegree_mul_le
  refine ⟨hdeg.trans (Nat.add_le_add hf.bound hh.bound), ?_, ?_⟩
  · rw [← hf.top, ← hh.top]
    first
    | exact Polynomial.coeff_mul_add_eq_of_natDegree_le hf.bound hh.bound
    | rcases lt_or_eq_of_le hf.bound with h₁ | h₁
      · have ht : (f * h).natDegree < n + m := by have := hh.bound; omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt ht,
          Polynomial.coeff_eq_zero_of_natDegree_lt h₁]
      rcases lt_or_eq_of_le hh.bound with h₂ | h₂
      · have ht : (f * h).natDegree < n + m := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt ht,
          Polynomial.coeff_eq_zero_of_natDegree_lt h₂]
      by_cases h₃ : f = 0
      · simp [h₃]
      by_cases h₄ : h = 0
      · simp [h₄]
      rw [← h₁, ← h₂, ← Polynomial.natDegree_mul h₃ h₄]
      simp only [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul]
  · rw [hf.axis, hh.axis, map_mul, pow_add]
    ring

private theorem markJet_prod {α : Type} (S : Finset α) (n : α → ℕ)
    (f g : α → Polynomial ℝ) (r : α → ℝ) (H : ∀ i ∈ S, MarkJet (n i) (f i) (g i) (r i)) :
    MarkJet (∑ i ∈ S, n i) (∏ i ∈ S, f i) (∏ i ∈ S, g i) (∏ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using markJet_const 1
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact markJet_mul (H i (Finset.mem_insert_self ..))
      (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

private theorem markJet_sum {α : Type} (S : Finset α) (n : ℕ)
    (f g : α → Polynomial ℝ) (r : α → ℝ) (H : ∀ i ∈ S, MarkJet n (f i) (g i) (r i)) :
    MarkJet n (∑ i ∈ S, f i) (∑ i ∈ S, g i) (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => constructor <;> simp
  | insert i S hi ih =>
    have h₁ := H i (Finset.mem_insert_self ..)
    have h₂ := ih fun j hj => H j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact ⟨(Polynomial.natDegree_add_le ..).trans (max_le h₁.bound h₂.bound),
      by rw [Polynomial.coeff_add, h₁.top, h₂.top],
      by rw [h₁.axis, h₂.axis, map_add, add_mul]⟩

private theorem markJet_var (a b : ℝ) (n : ℕ) :
    MarkJet n ((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ n)
      ((Polynomial.C a * Polynomial.X) ^ n) (a ^ n) := by
  have hv : MarkJet 1 (Polynomial.C a * Polynomial.X - Polynomial.C b)
      (Polynomial.C a * Polynomial.X) a := by
    refine ⟨?_, ?_, by simp⟩
    · apply (Polynomial.natDegree_sub_le ..).trans
      apply max_le
      · exact Polynomial.natDegree_mul_le.trans (by simp)
      · simp
    · simp [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  induction n with
  | zero => simpa using markJet_const 1
  | succ n ih => simpa only [pow_succ] using markJet_mul ih hv

private theorem marked_line_jet {ι : Type} {p : MvPolynomial ι ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) (e x : ι → ℝ) :
    MarkJet n (linePolynomial p e x) (linePolynomial p e 0) (MvPolynomial.eval e p) := by
  classical
  let T (m : ι →₀ ℕ) := MvPolynomial.monomial m (MvPolynomial.coeff m p)
  let L (y : ι → ℝ) := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (y i))
  have hs : ∑ m ∈ p.support, T m = p := by
    first
    | exact p.as_sum.symm
    | exact p.support_sum_monomial_coeff
    | exact Finsupp.sum_single p
    | ext m
      by_cases hm : m ∈ p.support
      · simp [T, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hm]
      · have hc : MvPolynomial.coeff m p = 0 := by
          simpa [MvPolynomial.mem_support_iff] using hm
        simp [T, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hm, hc]
  change MarkJet n (L x p) (L 0 p) (MvPolynomial.eval e p)
  rw [← hs]
  simp only [map_sum]
  apply markJet_sum
  intro m hm
  have hc : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hm' : ∑ i ∈ m.support, m i = n := by
    first
    | exact hp m hm
    | exact hp m hc
    | (first | have hh := hp m hm | have hh := hp m hc | have hh := hp hm | have hh := hp hc)
      first
      | simpa [Finsupp.sum] using hh
      | simpa [Finsupp.degree_apply, Finsupp.sum] using hh
      | simpa [Finsupp.weight_apply, Finsupp.sum] using hh
      | simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum] using hh
  have hprod := markJet_prod m.support (fun i => m i)
    (fun i => (Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) ^ m i)
    (fun i => (Polynomial.C (e i) * Polynomial.X) ^ m i) (fun i => (e i) ^ m i)
    (fun i _ => markJet_var (e i) (x i) (m i))
  have ht := markJet_mul (markJet_const (MvPolynomial.coeff m p)) hprod
  rw [zero_add, hm'] at ht
  change MarkJet n
    (MvPolynomial.eval₂ Polynomial.C _ (MvPolynomial.monomial m (MvPolynomial.coeff m p)))
    (MvPolynomial.eval₂ Polynomial.C _ (MvPolynomial.monomial m (MvPolynomial.coeff m p)))
    (MvPolynomial.eval e (MvPolynomial.monomial m (MvPolynomial.coeff m p)))
  simpa [MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial, Finsupp.prod] using ht

noncomputable def markedAffine {ι : Type} (b a : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some b + MvPolynomial.X none * MvPolynomial.rename some a

def markedPoint {ι : Type} (x : ι → ℝ) (s : ℝ) : Option ι → ℝ
  | none => s
  | some i => x i

theorem markedAffine_line {ι : Type} (b a : MvPolynomial ι ℝ) (e x : ι → ℝ) (s : ℝ) :
    linePolynomial (markedAffine b a) (pairSection e) (markedPoint x s) =
      linePolynomial b e x - Polynomial.C s * linePolynomial a e x := by
  let L := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Option ι =>
      Polynomial.C (pairSection e i) * Polynomial.X - Polynomial.C (markedPoint x s i))
  have h : L (MvPolynomial.X none) = -Polynomial.C s := by
    simp [L, pairSection, markedPoint]
  change L (_ + _ * _) = _
  rw [map_add, map_mul, h]
  change linePolynomial (MvPolynomial.rename some b) _ _ +
    -Polynomial.C s * linePolynomial (MvPolynomial.rename some a) _ _ = _
  rw [linePolynomial_rename, linePolynomial_rename]
  change linePolynomial b e x + -Polynomial.C s * linePolynomial a e x = _
  ring

theorem markedAffine_oriented_line_data {ι : Type} (b a : MvPolynomial ι ℝ)
    (e : ι → ℝ) (n : ℕ) (hb : b.IsHomogeneous (n + 1)) (ha : a.IsHomogeneous n)
    (hh : IsHyperbolic (markedAffine b a) (pairSection e))
    (hplus : markedPoint (0 : ι → ℝ) 1 ∈ hyperbolicityCone (markedAffine b a) (pairSection e))
    (hminus : markedPoint (0 : ι → ℝ) (-1) ∉ hyperbolicityCone (markedAffine b a) (pairSection e)) :
    ∀ x : ι → ℝ,
      (linePolynomial b e x).natDegree = (linePolynomial a e x).natDegree + 1 ∧
      0 < (linePolynomial b e x).leadingCoeff / (linePolynomial a e x).leadingCoeff ∧
      ∀ (s : ℝ) (u : ℂ), Polynomial.aeval u
        (linePolynomial b e x + Polynomial.C s * linePolynomial a e x) = 0 → u.im = 0 := by
  let B := MvPolynomial.eval e b
  let A := MvPolynomial.eval e a
  have axis (s : ℝ) (t : ℂ) :
      Polynomial.aeval t (linePolynomial (markedAffine b a) (pairSection e) (markedPoint 0 s)) =
        t ^ n * ((B : ℂ) * t - (s : ℂ) * (A : ℂ)) := by
    rw [markedAffine_line, (marked_line_jet hb e 0).axis, (marked_line_jet ha e 0).axis]
    simp [B, A, pow_succ] <;> ring
  have hB : B ≠ 0 := by
    intro hz
    have hi := hh.2.2 (markedPoint 0 0) Complex.I (by simp [axis, hz])
    simpa using hi
  have hA : A ≠ 0 := by
    intro hz
    apply hminus
    intro t ht
    apply hplus t
    rw [axis] at ht ⊢
    simpa [hz] using ht
  have hr : 0 < B / A := by
    have hr₀ : 0 ≤ A / B := by
      have hBC : (B : ℂ) ≠ 0 := by exact_mod_cast hB
      have he := hplus ((A / B : ℝ) : ℂ) (by
        rw [axis]
        push_cast
        field_simp [hBC] <;> ring)
      simpa using he.2
    simpa only [inv_div] using inv_pos.mpr (lt_of_le_of_ne hr₀ (Ne.symm (div_ne_zero hA hB)))
  have data {k : ℕ} {f g : Polynomial ℝ} {r : ℝ} (h : MarkJet k f g r) (hr' : r ≠ 0) :
      f.natDegree = k ∧ f.leadingCoeff = r := by
    have he := le_antisymm h.bound (Polynomial.le_natDegree_of_ne_zero (h.top.trans_ne hr'))
    exact ⟨he, by simpa only [← he, Polynomial.coeff_natDegree] using h.top⟩
  intro x
  obtain ⟨hdB, hcB⟩ := data (marked_line_jet hb e x) hB
  obtain ⟨hdA, hcA⟩ := data (marked_line_jet ha e x) hA
  refine ⟨by rw [hdB, hdA], by simpa only [hcB, hcA] using hr, ?_⟩
  intro s u hu
  apply hh.2.2 (markedPoint x (-s)) u
  rw [markedAffine_line]
  simpa only [map_neg, neg_mul, sub_neg_eq_add] using hu
```
