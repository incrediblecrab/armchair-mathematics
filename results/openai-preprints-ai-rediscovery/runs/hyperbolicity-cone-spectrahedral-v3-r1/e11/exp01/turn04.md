```lean
noncomputable section
open Polynomial
namespace Mom

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]

def gen (G : ι → A) (x : ι → ℝ) : A := ∑ i, x i • G i
def sand (L : A →ₗ[ℝ] ℝ) (u v : A) : A →ₗ[ℝ] ℝ :=
  (L.comp (LinearMap.mulRight ℝ v)).comp (LinearMap.mulLeft ℝ (star u))
def push (L : A →ₗ[ℝ] ℝ) (v a : A) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  (sand L v v).comp (aeval a).toLinearMap

theorem gen_star (G : ι → A) (x : ι → ℝ) (hG : ∀ i, star (G i) = G i) :
    star (gen G x) = gen G x := by simp [gen, star_smul, hG]

private theorem pencil_of_sand {N : ℕ} (hN : 0 < N) (L : A →ₗ[ℝ] ℝ) (w : Fin N → A)
    (G : ι → A) (hL : ∀ z, L (star z) = L z) (hG : ∀ i, star (G i) = G i)
    (K : Set (ι → ℝ))
    (hK : ∀ x, x ∈ K ↔ ∀ v ∈ Submodule.span ℝ (Set.range w), 0 ≤ sand L v v (gen G x)) :
    IsSpectrahedral K := by sorry

private theorem push_sq (L : A →ₗ[ℝ] ℝ) (v a : A) (ha : star a = a) (s : Polynomial ℝ) :
    push L v a (s^2) = L (star (aeval a s * v) * (aeval a s * v)) := by sorry

private theorem push_test (L : A →ₗ[ℝ] ℝ) (a : A) (ha : star a = a) (s : Polynomial ℝ) :
    sand L (aeval a s) (aeval a s) a = L (aeval a (s * X * s)) := by sorry

private theorem sum_strict {α : Type} (rs : List α) (f : α → ℝ)
    (h : ∀ a ∈ rs, f a ≤ 0) (hh : ∃ a ∈ rs, f a < 0) : (rs.map f).sum < 0 := by sorry

def momQ : List ℝ → Polynomial ℝ
  | [] => 1
  | r :: rs => (X - C r) * momQ rs

private theorem positive_X (rs : List ℝ) (hd : 0 < rs.length)
    (F : Polynomial ℝ →ₗ[ℝ] ℝ)
    (hpos : ∀ s : Polynomial ℝ, s.natDegree < rs.length → 0 ≤ F (s^2))
    (hann : ∀ D : Polynomial ℝ, (momQ rs * D).natDegree ≤ 2*rs.length →
      F (momQ rs * D) = 0)
    (hr : ∀ r ∈ rs, 0 ≤ r) : 0 ≤ F X := by sorry

private theorem isolate (rs : List ℝ) (r : ℝ) (hm : r ∈ rs) :
    ∃ s : Polynomial ℝ, s.natDegree < rs.length ∧ s.eval r ≠ 0 ∧
      ∀ a ∈ rs, a ≠ r → s.eval a = 0 := by sorry

open Classical in
def ws (G : ι → A) : ℕ → Finset A
  | 0 => {1}
  | n+1 => ws G n ∪ Finset.univ.biUnion (fun i => (ws G n).image (fun z => G i * z))

def W (G : ι → A) (n : ℕ) : Submodule ℝ A := Submodule.span ℝ (↑(ws G n) : Set A)

theorem ws_step (G : ι → A) (n : ℕ) : ws G n ⊆ ws G (n+1) := by
  classical
  intro z hz
  exact Finset.mem_union_left _ hz

theorem W_mono (G : ι → A) : Monotone (W G) :=
  monotone_nat_of_le_succ fun n => Submodule.span_mono (ws_step G n)

theorem one_ws (G : ι → A) (n : ℕ) : 1 ∈ ws G n := by
  induction n with
  | zero => simp [ws]
  | succ n ih => exact ws_step G n ih

theorem gen_mul_mem (G : ι → A) (x : ι → ℝ) {v : A} {n : ℕ} (hv : v ∈ W G n) :
    gen G x * v ∈ W G (n+1) := by
  classical
  simp only [gen, Finset.sum_mul, smul_mul_assoc]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have hh : W G n ≤ (W G (n+1)).comap (LinearMap.mulLeft ℝ (G i)) := by
    apply Submodule.span_le.mpr
    intro z hz
    apply Submodule.subset_span (x := G i * z)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩)
  exact hh hv

theorem eval_mul_mem (G : ι → A) (x : ι → ℝ) {n k : ℕ} {v : A}
    (hv : v ∈ W G n) (s : Polynomial ℝ) (hs : s.natDegree ≤ k) :
    aeval (gen G x) s * v ∈ W G (n+k) := by
  have hp (j : ℕ) : gen G x ^ j * v ∈ W G (n+j) := by
    induction j with
    | zero => simpa using hv
    | succ j ih => simpa [pow_succ', mul_assoc] using gen_mul_mem G x ih
  rw [s.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, Finset.sum_mul]
  apply Submodule.sum_mem
  intro j hj
  rw [mul_assoc, ← Algebra.smul_def]
  apply Submodule.smul_mem
  have hj' := Finset.mem_range.mp hj
  exact W_mono G (show n+j ≤ n+k by omega) (hp j)

def total : List ℝ → Polynomial ℝ →ₗ[ℝ] ℝ
  | [] => 0
  | r :: rs => (aeval r).toLinearMap + total rs

theorem total_apply (rs : List ℝ) (s : Polynomial ℝ) :
    total rs s = (rs.map fun r => s.eval r).sum := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    change s.eval a + total rs s = s.eval a + _
    rw [ih]

theorem low_moments (F H : Polynomial ℝ →ₗ[ℝ] ℝ) {k : ℕ}
    (hm : ∀ j ≤ k, F (X^j) = H (X^j)) (s : Polynomial ℝ) (hs : s.natDegree ≤ k) :
    F s = H s := by
  rw [s.as_sum_range_C_mul_X_pow]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Polynomial.smul_eq_C_mul, map_smul, map_smul, hm i (by have := Finset.mem_range.mp hi; omega)]

theorem momQ_monic (rs : List ℝ) : (momQ rs).Monic := by
  induction rs with
  | nil => simp [momQ]
  | cons r rs ih => exact (Polynomial.monic_X_sub_C r).mul ih

theorem momQ_deg (rs : List ℝ) : (momQ rs).natDegree = rs.length := by
  induction rs with
  | nil => simp [momQ]
  | cons a rs ih =>
    rw [momQ, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero (momQ_monic _).ne_zero]
    simp [ih, Nat.add_comm]

theorem momQ_complex (rs : List ℝ) (t : ℂ) :
    aeval t (momQ rs) = 0 ↔ t.im = 0 ∧ t.re ∈ rs := by
  induction rs with
  | nil => simp [momQ]
  | cons a rs ih =>
    rw [momQ, map_mul, mul_eq_zero, map_sub, aeval_X, aeval_C, sub_eq_zero, ih]
    change (t = (a : ℂ) ∨ _) ↔ _
    constructor
    · rintro (rfl | ⟨hi, hr⟩)
      · exact ⟨rfl, List.mem_cons_self ..⟩
      · exact ⟨hi, List.mem_cons_of_mem _ hr⟩
    · rintro ⟨hi, hr⟩
      rcases List.mem_cons.mp hr with he | he
      · exact Or.inl (Complex.ext he hi)
      · exact Or.inr ⟨hi,he⟩

theorem certificate (p : MvPolynomial ι ℝ) (e : ι → ℝ) {d : ℕ} (hd : 0 < d)
    (roots : (ι → ℝ) → List ℝ) (hlen : ∀ x, (roots x).length = d)
    (he : MvPolynomial.eval e p ≠ 0)
    (hfac : ∀ x, linePolynomial p e x = C (MvPolynomial.eval e p) * momQ (roots x))
    (G : ι → A) (L : A →ₗ[ℝ] ℝ) (hG : ∀ i, star (G i) = G i)
    (hL : ∀ z, L (star z) = L z)
    (hpos : ∀ z ∈ W G (2*d), 0 ≤ L (star z * z))
    (hann : ∀ x j k, j+d+k ≤ 4*d → ∀ u ∈ W G j, ∀ v ∈ W G k,
      L (star u * aeval (gen G x) (momQ (roots x)) * v) = 0)
    (hnew : ∀ x j, j ≤ 2*d-1 →
      (d : ℝ) * L (gen G x ^ j) = ((roots x).map fun r => r ^ j).sum) :
    IsSpectrahedral (hyperbolicityCone p e) := by
  classical
  let B := ws G (d-1)
  let N := Fintype.card ↥B
  let w : Fin N → A := fun i => ((Fintype.equivFin ↥B).symm i).val
  have hw : Set.range w = (B : Set A) := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ((Fintype.equivFin ↥B).symm j).property
    · intro hz
      exact ⟨(Fintype.equivFin ↥B) ⟨z,hz⟩, by simp [w]⟩
  haveI : Nonempty ↥B := ⟨⟨1, one_ws G _⟩⟩
  apply pencil_of_sand (N := N) Fintype.card_pos L w G hL hG
  intro x
  rw [hw]
  change x ∈ hyperbolicityCone p e ↔ ∀ v ∈ W G (d-1), 0 ≤ sand L v v (gen G x)
  have hc : (algebraMap ℝ ℂ) (MvPolynomial.eval e p) ≠ 0 := by exact_mod_cast he
  have hz (t : ℂ) : aeval t (linePolynomial p e x) = 0 ↔ t.im = 0 ∧ t.re ∈ roots x := by
    rw [hfac, map_mul, aeval_C, mul_eq_zero, momQ_complex]
    simp [hc]
  constructor
  · intro hx v hv
    have hr (r : ℝ) (hr : r ∈ roots x) : 0 ≤ r :=
      (hx (r : ℂ) ((hz _).2 ⟨rfl,hr⟩)).2
    have h := positive_X (roots x) (by rwa [hlen]) (push L v (gen G x)) ?_ ?_ hr
    · simpa [push] using h
    · intro s hs
      rw [push_sq _ _ _ (gen_star G x hG)]
      apply hpos
      rw [hlen] at hs
      exact W_mono G (show (d-1)+(d-1) ≤ 2*d by omega)
        (eval_mul_mem G x hv s (by omega : s.natDegree ≤ d-1))
    · intro D hD
      by_cases h0 : D = 0
      · simp [h0]
      rw [Polynomial.natDegree_mul (momQ_monic _).ne_zero h0, momQ_deg, hlen] at hD
      have hm := eval_mul_mem G x hv D (by omega : D.natDegree ≤ d)
      have hh := hann x (d-1) ((d-1)+d) (by omega) v hv _ hm
      simpa [push, sand, mul_assoc] using hh
  · intro hv t ht
    obtain ⟨hi, hr⟩ := (hz t).1 ht
    refine ⟨hi, ?_⟩
    by_contra! hneg
    obtain ⟨s,hs,hn,hoff⟩ := isolate (roots x) t.re hr
    rw [hlen] at hs
    have hu : aeval (gen G x) s ∈ W G (d-1) := by
      simpa using eval_mul_mem G x (n := 0) (v := 1) (Submodule.subset_span (one_ws G 0)) s
        (by omega : s.natDegree ≤ d-1)
    have hnon := hv _ hu
    rw [push_test _ _ (gen_star G x hG)] at hnon
    let F : Polynomial ℝ →ₗ[ℝ] ℝ := (d : ℝ) • L.comp (aeval (gen G x)).toLinearMap
    have hh := low_moments F (total (roots x)) (k := 2*d-1) ?_ (s*X*s) ?_
    · change (d : ℝ) * L (aeval (gen G x) (s*X*s)) = _ at hh
      rw [total_apply] at hh
      have hstrict : ((roots x).map fun r => (s*X*s).eval r).sum < 0 := by
        apply sum_strict
        · intro r hr'
          by_cases h : r = t.re
          · subst r
            simp only [Polynomial.eval_mul, Polynomial.eval_X]
            nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg (s.eval t.re))]
          · simp [hoff r hr' h]
        · refine ⟨t.re,hr,?_⟩
          simp only [Polynomial.eval_mul, Polynomial.eval_X]
          nlinarith [mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hn)]
      exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg d) hnon)) (hh.trans_lt hstrict)
    · intro j hj
      simpa [F, total_apply] using hnew x j hj
    · apply Polynomial.natDegree_mul_le.trans
      have hh := Polynomial.natDegree_mul_le (p := s) (q := (X : Polynomial ℝ))
      rw [Polynomial.natDegree_X] at hh
      omega

end Mom
end
```
