```lean
noncomputable section
open Polynomial
namespace Mom

def momQ : List ℝ → Polynomial ℝ
  | [] => 1
  | r :: rs => (X - C r) * momQ rs

theorem momQ_deg_le (rs : List ℝ) : (momQ rs).natDegree ≤ rs.length := by
  induction rs with
  | nil => simp [momQ]
  | cons r rs ih =>
    calc
      _ ≤ (X - C r : Polynomial ℝ).natDegree + (momQ rs).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (r :: rs).length := by simp; omega

theorem mom_square_mod (rs : List ℝ) (b : ℝ) (hp : ∀ r ∈ rs, 0 < r + b) :
    ∃ s D : Polynomial ℝ, (s = 0 ∨ s.natDegree < rs.length) ∧
      s ^ 2 - (X + C b) = momQ rs * D := by
  induction rs with
  | nil => exact ⟨0, -(X + C b), Or.inl rfl, by simp [momQ]⟩
  | cons r rs ih =>
    obtain ⟨s, D, hs, hD⟩ := ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    have hr := hp r (List.mem_cons_self ..)
    let Q := momQ rs
    have he : (s.eval r)^2 - (r+b) = Q.eval r * D.eval r := by
      simpa [Q] using congrArg (Polynomial.eval r) hD
    have hc : ∃ c : ℝ, D.eval r + 2*c*s.eval r + c^2*Q.eval r = 0 := by
      by_cases h : Q.eval r = 0
      · have hn : s.eval r ≠ 0 := by
          intro hz
          rw [hz, h] at he
          nlinarith
        refine ⟨-(D.eval r)/(2*s.eval r), ?_⟩
        rw [h]
        field_simp [hn] <;> ring
      · refine ⟨(Real.sqrt (r+b) - s.eval r) / Q.eval r, ?_⟩
        field_simp [h] <;> nlinarith [Real.sq_sqrt hr.le,
          congrArg (fun z : ℝ => z * Q.eval r) he]
    let c := hc.choose
    let B : Polynomial ℝ := D + 2*C c*s + C c^2*Q
    have hdiv : X - C r ∣ B := Polynomial.dvd_iff_isRoot.mpr (by
      simpa [Polynomial.IsRoot, B, c] using hc.choose_spec)
    obtain ⟨T, hT⟩ := hdiv
    refine ⟨s + C c * Q, T, Or.inr ?_, ?_⟩
    · have h1 : s.natDegree ≤ rs.length := by
        rcases hs with h | h
        · simp [h]
        · omega
      have h2 : (C c * Q).natDegree ≤ rs.length := by
        exact (Polynomial.natDegree_mul_le.trans (by simpa [Q] using momQ_deg_le rs))
      calc
        _ ≤ max s.natDegree (C c * Q).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ rs.length := max_le h1 h2
        _ < (r :: rs).length := by simp
    · calc
        (s + C c * Q)^2 - (X + C b) =
            (s^2 - (X + C b)) + Q*(2*C c*s + C c^2*Q) := by ring
        _ = Q * B := by rw [hD]; dsimp [Q, B]; ring
        _ = momQ (r :: rs) * T := by rw [hT]; dsimp [Q, momQ]; ring

theorem mom_positive_X (rs : List ℝ) (hd : 0 < rs.length)
    (F : Polynomial ℝ →ₗ[ℝ] ℝ)
    (hpos : ∀ s : Polynomial ℝ, s.natDegree < rs.length → 0 ≤ F (s^2))
    (hann : ∀ D : Polynomial ℝ, (momQ rs * D).natDegree ≤ 2*rs.length →
      F (momQ rs * D) = 0)
    (hr : ∀ r ∈ rs, 0 ≤ r) : 0 ≤ F X := by
  by_contra! h
  let b := -F X / (|F 1| + 1)
  have hb : 0 < b := div_pos (neg_pos.mpr h) (by positivity)
  have he : b * (|F 1| + 1) = -F X := div_mul_cancel₀ _ (by positivity)
  obtain ⟨s, D, hs, hD⟩ := mom_square_mod rs b
    (fun r hmem => add_pos_of_nonneg_of_pos (hr r hmem) hb)
  have hs' : s.natDegree < rs.length := by
    rcases hs with hs | hs
    · simpa [hs] using hd
    · exact hs
  have hdeg : (momQ rs * D).natDegree ≤ 2 * rs.length := by
    rw [← hD]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · rw [sq]
      exact Polynomial.natDegree_mul_le.trans (by omega)
    · apply (Polynomial.natDegree_add_le _ _).trans
      simp
      omega
  have hz := congrArg F hD
  have hC : C b = b • (1 : Polynomial ℝ) := by simp [Polynomial.smul_eq_C_mul]
  simp only [map_sub, map_add, hC, map_smul, smul_eq_mul, hann D hdeg] at hz
  have hv := hpos s hs'
  nlinarith only [hz, hv, hb, he, mul_le_mul_of_nonneg_left (le_abs_self (F 1)) hb.le]

theorem momQ_eval_zero (rs : List ℝ) (r : ℝ) : (momQ rs).eval r = 0 ↔ r ∈ rs := by
  induction rs with
  | nil => simp [momQ]
  | cons a rs ih => simp [momQ, mul_eq_zero, sub_eq_zero, ih]

theorem mom_isolate (rs : List ℝ) (r : ℝ) (hm : r ∈ rs) :
    ∃ s : Polynomial ℝ, s.natDegree < rs.length ∧ s.eval r ≠ 0 ∧
      ∀ a ∈ rs, a ≠ r → s.eval a = 0 := by
  induction rs with
  | nil => simp at hm
  | cons a rs ih =>
    by_cases ha : a = r
    · subst a
      by_cases h : r ∈ rs
      · obtain ⟨s,hd,hn,hz⟩ := ih h
        refine ⟨s, by simp; omega, hn, ?_⟩
        intro z hmem hne
        exact hz z ((List.mem_cons.mp hmem).resolve_left hne) hne
      · refine ⟨momQ rs, lt_of_le_of_lt (momQ_deg_le _) (by simp),
          fun he => h ((momQ_eval_zero _ _).mp he), ?_⟩
        intro z hmem hne
        exact (momQ_eval_zero _ _).mpr ((List.mem_cons.mp hmem).resolve_left hne)
    · obtain ⟨s,hd,hn,hz⟩ := ih ((List.mem_cons.mp hm).resolve_left (Ne.symm ha))
      refine ⟨(X-C a)*s, ?_, ?_, ?_⟩
      · apply lt_of_le_of_lt Polynomial.natDegree_mul_le
        simp
        omega
      · simp [sub_ne_zero.mpr (Ne.symm ha), hn]
      · intro z hmem hne
        rcases List.mem_cons.mp hmem with he | he
        · simp [he]
        · simp [hz z he hne]

variable {ι A : Type} [Fintype ι] [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]

def gen (G : ι → A) (x : ι → ℝ) : A := ∑ i, x i • G i

def sand (L : A →ₗ[ℝ] ℝ) (u v : A) : A →ₗ[ℝ] ℝ :=
  (L.comp (LinearMap.mulRight ℝ v)).comp (LinearMap.mulLeft ℝ (star u))

def block {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (a : A) :
    Matrix (Fin N) (Fin N) ℝ := fun j k => sand L (w j) (w k) a

def mix {N : ℕ} (w : Fin N → A) (v : Fin N → ℝ) : A := ∑ j, v j • w j

theorem block_sum {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (G : ι → A) (x : ι → ℝ) :
    (∑ i, x i • block L w (G i)) = block L w (gen G x) := by
  ext j k
  simp [block, gen, Matrix.sum_apply]

theorem block_symm {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (a : A)
    (hL : ∀ z, L (star z) = L z) (ha : star a = a) : (block L w a).IsSymm := by
  ext j k
  change L (star (w k) * a * w j) = L (star (w j) * a * w k)
  simpa only [star_mul, star_star, ha, mul_assoc] using hL (star (w j) * a * w k)

theorem gen_star (G : ι → A) (x : ι → ℝ) (hG : ∀ i, star (G i) = G i) :
    star (gen G x) = gen G x := by simp [gen, star_smul, hG]

theorem block_quad {N : ℕ} (L : A →ₗ[ℝ] ℝ) (w : Fin N → A) (a : A) (v : Fin N → ℝ) :
    glueQ (block L w a) v = sand L (mix w v) (mix w v) a := by
  simp [glueQ, block, sand, mix, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, star_smul, mul_left_comm, mul_comm, mul_assoc]

theorem pencil_of_sand {N : ℕ} (hN : 0 < N) (L : A →ₗ[ℝ] ℝ) (w : Fin N → A)
    (G : ι → A) (hL : ∀ z, L (star z) = L z) (hG : ∀ i, star (G i) = G i)
    (K : Set (ι → ℝ))
    (hK : ∀ x, x ∈ K ↔ ∀ v ∈ Submodule.span ℝ (Set.range w), 0 ≤ sand L v v (gen G x)) :
    IsSpectrahedral K := by
  classical
  refine ⟨N, hN, fun i => block L w (G i), fun i => block_symm L w _ hL (hG i), ?_⟩
  ext x
  change x ∈ K ↔ (∑ i, x i • block L w (G i)).PosSemidef
  rw [block_sum, hK, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hs := block_symm L w _ hL (gen_star G x hG)
  constructor
  · intro h
    constructor
    · ext j k
      exact congrFun (congrFun hs j) k
    · intro v
      rw [← glueQ_eq, block_quad]
      exact h _ ((Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨v,rfl⟩)
  · rintro ⟨_, hp⟩ z hz
    obtain ⟨v,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
    simpa only [← glueQ_eq, block_quad, mix] using hp v

theorem poly_star (a : A) (ha : star a = a) (f : Polynomial ℝ) :
    star (aeval a f) = aeval a f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      ← Algebra.smul_def]
    simp [star_smul, ha]

def push (L : A →ₗ[ℝ] ℝ) (v a : A) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  (sand L v v).comp (aeval a).toLinearMap

theorem push_sq (L : A →ₗ[ℝ] ℝ) (v a : A) (ha : star a = a) (s : Polynomial ℝ) :
    push L v a (s^2) = L (star (aeval a s * v) * (aeval a s * v)) := by
  simp [push, sand, sq, star_mul, poly_star a ha, mul_assoc]

theorem push_test (L : A →ₗ[ℝ] ℝ) (a : A) (ha : star a = a) (s : Polynomial ℝ) :
    sand L (aeval a s) (aeval a s) a = L (aeval a (s * X * s)) := by
  simp [sand, poly_star a ha]

theorem sum_strict {α : Type} (rs : List α) (f : α → ℝ)
    (h : ∀ a ∈ rs, f a ≤ 0) (hh : ∃ a ∈ rs, f a < 0) : (rs.map f).sum < 0 := by
  have aux (l : List α) (hl : ∀ z ∈ l, f z ≤ 0) : (l.map f).sum ≤ 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      exact add_nonpos (hl _ (List.mem_cons_self ..))
        (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
  induction rs with
  | nil => simp at hh
  | cons a rs ih =>
    have ht (z) (hz : z ∈ rs) := h z (List.mem_cons_of_mem _ hz)
    obtain ⟨z,hz,hneg⟩ := hh
    rcases List.mem_cons.mp hz with he | he
    · subst z
      exact add_neg_of_neg_of_nonpos hneg (aux rs ht)
    · exact add_neg_of_nonpos_of_neg (h a (List.mem_cons_self ..)) (ih ht ⟨z,he,hneg⟩)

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
    change G i * z ∈ Submodule.span ℝ (↑(ws G (n+1)) : Set A)
    apply Submodule.subset_span
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩)
  exact hh hv

theorem eval_mul_mem (G : ι → A) (x : ι → ℝ) {n k : ℕ} {v : A}
    (hv : v ∈ W G n) (s : Polynomial ℝ) (hs : s.natDegree ≤ k) :
    aeval (gen G x) s * v ∈ W G (n+k) := by
  have hp (j : ℕ) : gen G x ^ j * v ∈ W G (n+j) := by
    induction j with
    | zero => simpa using hv
    | succ j ih => simpa [pow_succ', mul_assoc, Nat.add_assoc] using gen_mul_mem G x ih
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
    simp only [List.map_cons, List.sum_cons]
    change s.eval a + total rs s = s.eval a + (rs.map fun r => s.eval r).sum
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
  have hz (t : ℂ) : aeval t (linePolynomial p e x) = 0 ↔ t.im = 0 ∧ t.re ∈ roots x := by
    rw [hfac, map_mul, aeval_C, mul_eq_zero, momQ_complex]
    simp [he]
  constructor
  · intro hx v hv
    have hr (r : ℝ) (hr : r ∈ roots x) : 0 ≤ r :=
      (hx (r : ℂ) ((hz _).2 ⟨rfl,hr⟩)).2
    have h := mom_positive_X (roots x) (by rwa [hlen]) (push L v (gen G x)) ?_ ?_ hr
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
    obtain ⟨s,hs,hn,hoff⟩ := mom_isolate (roots x) t.re hr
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
