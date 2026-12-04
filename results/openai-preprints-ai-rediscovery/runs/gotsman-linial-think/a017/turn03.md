```lean
-- A finite rank test for constructing sparse seeds. Starting with the Gram
-- matrix of degree-d features, eliminate a proposed zero set Z. The nonzero
-- residual diagonal is exactly the support of ONE degree-d polynomial.
-- Thus candidate supports can be searched without searching over coefficients.
noncomputable def flatKernelResidual {X : Type*} :
    List X → (X → X → ℝ) → X → X → ℝ
  | [], K => K
  | z :: zs, K => flatKernelResidual zs
      (fun x y => K x y - K x z / K z z * K z y)

noncomputable def flatDot {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i, u i * v i

private theorem fk_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    flatDot u v = flatDot v u :=
  Finset.sum_congr rfl fun i _ => mul_comm _ _

private noncomputable def fkProj {ι : Type*} [Fintype ι] (b u : ι → ℝ) (i : ι) :=
  u i - flatDot u b / flatDot b b * b i

private theorem fk_left {ι : Type*} [Fintype ι] (b u v : ι → ℝ) :
    flatDot (fkProj b u) v =
      flatDot u v - flatDot u b / flatDot b b * flatDot b v := by
  simp only [fkProj, flatDot, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem fk_adj {ι : Type*} [Fintype ι] (b u v : ι → ℝ) :
    flatDot u (fkProj b v) = flatDot (fkProj b u) v := by
  rw [fk_comm u (fkProj b v)]
  simp only [fk_left]
  rw [fk_comm v u, fk_comm b u, fk_comm b v]
  ring

private theorem fk_zero {ι : Type*} [Fintype ι] {b : ι → ℝ}
    (h : flatDot b b = 0) (i : ι) : b i = 0 := by
  have h₁ : b i * b i ≤ flatDot b b :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (b j)) (Finset.mem_univ i)
  rw [h] at h₁
  rcases mul_eq_zero.mp (le_antisymm h₁ (mul_self_nonneg _)) with h₂ | h₂ <;> exact h₂

private theorem fk_orth {ι : Type*} [Fintype ι] (b u : ι → ℝ) :
    flatDot (fkProj b u) b = 0 := by
  rw [fk_left]
  by_cases h : flatDot b b = 0
  · have hu : flatDot u b = 0 := by simp [flatDot, fk_zero h]
    simp [h, hu]
  · field_simp [h]

private theorem fk_gram {ι : Type*} [Fintype ι] (b u v : ι → ℝ) :
    flatDot (fkProj b u) (fkProj b v) =
      flatDot u v - flatDot u b / flatDot b b * flatDot b v := by
  calc
    _ = flatDot (fkProj b u) v := by
      rw [fk_comm (fkProj b u) (fkProj b v), fk_left,
        fk_comm b (fkProj b u), fk_orth, mul_zero, sub_zero, fk_comm v (fkProj b u)]
    _ = _ := fk_left b u v

theorem flatKernel_separates {X ι : Type*} [Fintype ι] (zs : List X)
    (v : X → ι → ℝ) (x : X) :
    flatKernelResidual zs (fun a b => flatDot (v a) (v b)) x x ≠ 0 ↔
      ∃ c : ι → ℝ, (∀ z ∈ zs, flatDot c (v z) = 0) ∧ flatDot c (v x) ≠ 0 := by
  induction zs generalizing v with
  | nil =>
    change flatDot (v x) (v x) ≠ 0 ↔ _
    constructor
    · exact fun h => ⟨v x, by simp, h⟩
    · rintro ⟨c, _, hc⟩ h
      exact hc (by simp [flatDot, fk_zero h])
  | cons z zs ih =>
    let w (y : X) := fkProj (v z) (v y)
    have hg : (fun a b => flatDot (w a) (w b)) =
        (fun a b => flatDot (v a) (v b) -
          flatDot (v a) (v z) / flatDot (v z) (v z) * flatDot (v z) (v b)) := by
      funext a b
      exact fk_gram _ _ _
    rw [flatKernelResidual, ← hg, ih w]
    constructor
    · rintro ⟨c, hc, hx⟩
      refine ⟨fkProj (v z) c, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with h | h
        · subst a
          exact fk_orth _ _
        · exact (fk_adj (v z) c (v a)).symm.trans (hc a h)
      · exact fun hh => hx ((fk_adj (v z) c (v x)).trans hh)
    · rintro ⟨c, hc, hx⟩
      have hz : flatDot c (v z) = 0 := hc z (by simp)
      have eqv (a : X) : flatDot c (w a) = flatDot c (v a) := by
        change flatDot c (fkProj (v z) (v a)) = _
        rw [fk_adj, fk_left, hz]
        simp
      refine ⟨c, ?_, fun h => hx ((eqv x).symm.trans h)⟩
      intro a ha
      exact (eqv a).trans (hc a (by simp [ha]))

private theorem fk_pack {X ι : Type*} [Fintype ι] (v : X → ι → ℝ)
    (Z : List X) (S : Finset X)
    (h : ∀ x ∈ S, ∃ c : ι → ℝ,
      (∀ z ∈ Z, flatDot c (v z) = 0) ∧ flatDot c (v x) ≠ 0) :
    ∃ c : ι → ℝ, (∀ z ∈ Z, flatDot c (v z) = 0) ∧
      ∀ x ∈ S, flatDot c (v x) ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [flatDot], by simp⟩
  | @insert a S ha ih =>
    obtain ⟨u, hu, hn⟩ := ih (fun x hx => h x (by simp [hx]))
    by_cases h₀ : flatDot u (v a) = 0
    · obtain ⟨w, hw, hwa⟩ := h a (by simp)
      let T := (∑ x ∈ S, |flatDot w (v x) / flatDot u (v x)|) + 1
      let c (i : ι) := T * u i + w i
      have ev (x : X) : flatDot c (v x) = T * flatDot u (v x) + flatDot w (v x) := by
        simp only [c, flatDot, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      refine ⟨c, fun z hz => by rw [ev, hu z hz, hw z hz, mul_zero, add_zero], ?_⟩
      intro x hx he
      rw [ev] at he
      rcases Finset.mem_insert.mp hx with hxa | hx
      · subst x
        exact hwa (by simpa only [h₀, mul_zero, zero_add] using he)
      · have hb : |flatDot w (v x) / flatDot u (v x)| ≤
            ∑ y ∈ S, |flatDot w (v y) / flatDot u (v y)| :=
          Finset.single_le_sum
            (fun y _ => abs_nonneg (flatDot w (v y) / flatDot u (v y))) hx
        have hlt : |flatDot w (v x) / flatDot u (v x)| < T := by
          dsimp only [T]
          linarith only [hb]
        have hr : flatDot w (v x) / flatDot u (v x) = -T := by
          apply (div_eq_iff (hn x hx)).mpr
          linarith only [he]
        rw [hr, abs_neg] at hlt
        exact (not_lt_of_ge (le_abs_self T)) hlt
    · refine ⟨u, hu, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h₀
      · exact hn x hx

theorem flatKernelPolynomial {n d : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial (Fin n) ℝ)
    (hp : ∀ i, IsMultilinear (p i)) (hd : ∀ i, (p i).totalDegree ≤ d)
    (Z : List (Cube n)) :
    ∃ q : MvPolynomial (Fin n) ℝ, IsMultilinear q ∧ q.totalDegree ≤ d ∧
      (∀ z ∈ Z, polynomialValue q z = 0) ∧
      ∀ x, polynomialValue q x ≠ 0 ↔
        flatKernelResidual Z (fun a b =>
          ∑ i, polynomialValue (p i) a * polynomialValue (p i) b) x x ≠ 0 := by
  classical
  let v (x : Cube n) (i : ι) := polynomialValue (p i) x
  let K (a b : Cube n) := flatDot (v a) (v b)
  let S := Finset.univ.filter fun x => flatKernelResidual Z K x x ≠ 0
  obtain ⟨c, hc, hn⟩ := fk_pack v Z S (fun x hx =>
    (flatKernel_separates Z v x).mp (Finset.mem_filter.mp hx).2)
  let Q (s : Finset ι) : MvPolynomial (Fin n) ℝ :=
    ∑ i ∈ s, MvPolynomial.C (c i) * p i
  have good (s : Finset ι) : IsMultilinear (Q s) ∧ (Q s).totalDegree ≤ d := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Q, Finset.sum_empty]
      exact ⟨by intro m hm; simp at hm, by simp⟩
    | @insert i s hi ih =>
      have he : Q (insert i s) = MvPolynomial.C (c i) * p i + Q s :=
        Finset.sum_insert hi
      rw [he]
      constructor
      · intro m hm j
        by_cases h₁ : m ∈ (p i).support
        · exact hp i m h₁ j
        by_cases h₂ : m ∈ (Q s).support
        · exact ih.1 m h₂ j
        have h₃ : (p i).coeff m = 0 := by
          by_contra hh
          exact h₁ (MvPolynomial.mem_support_iff.mpr hh)
        have h₄ : (Q s).coeff m = 0 := by
          by_contra hh
          exact h₂ (MvPolynomial.mem_support_iff.mpr hh)
        exact False.elim ((MvPolynomial.mem_support_iff.mp hm)
          (by simp [MvPolynomial.coeff_C_mul, h₃, h₄]))
      · apply (MvPolynomial.totalDegree_add _ _).trans
        refine max_le ?_ ih.2
        apply (MvPolynomial.totalDegree_mul _ _).trans
        simpa using hd i
  have ev (x : Cube n) : polynomialValue (Q Finset.univ) x = flatDot c (v x) := by
    simp [Q, flatDot, v, polynomialValue]
  refine ⟨Q Finset.univ, (good _).1, (good _).2, fun z hz => (ev z).trans (hc z hz), ?_⟩
  intro x
  rw [ev]
  change flatDot c (v x) ≠ 0 ↔ flatKernelResidual Z K x x ≠ 0
  exact ⟨fun h => (flatKernel_separates Z v x).mpr ⟨c, hc, h⟩,
    fun h => hn x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
```
