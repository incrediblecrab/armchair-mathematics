```lean
noncomputable def flatKernelResidual {X : Type*} :
    List X → (X → X → ℝ) → X → X → ℝ
  | [], K => K
  | z :: zs, K => flatKernelResidual zs
      (fun x y => K x y - K x z / K z z * K z y)

noncomputable def flatDot {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i, u i * v i

private theorem fk_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    flatDot u v = flatDot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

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
  · field_simp [h] <;> ring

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

-- A signed list of vertices encodes not only supports but threshold labels.
-- A vertex takes its label when projection onto the pivot complement kills it.
noncomputable def flatFlagReplay {X : Type*} :
    List (X × Bool) → (X → X → ℝ) → X → ℝ
  | [], _, _ => 0
  | (z, s) :: tail, K, x =>
    let K' a b := K a b - K a z / K z z * K z b
    if K' x x = 0 then vcG (if s then -(K z x) else K z x)
    else flatFlagReplay tail K' x

private theorem fk_diag_pos {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (h : flatDot a a ≠ 0) : 0 < flatDot a a := by
  have hn : 0 ≤ flatDot a a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  exact lt_of_le_of_ne hn (Ne.symm h)

-- Removing a pivot of minimum squared normalized margin preserves every
-- surviving sign strictly, including when several rows minimize the margin.
private theorem fk_margin {ι : Type*} [Fintype ι] (c b a : ι → ℝ)
    (hb : flatDot b b ≠ 0) (hc : flatDot c b ≠ 0)
    (hm : (flatDot c b)^2 * flatDot a a ≤ (flatDot c a)^2 * flatDot b b)
    (hw : flatDot (fkProj b a) (fkProj b a) ≠ 0) :
    0 < flatDot c a * flatDot c (fkProj b a) := by
  let H := flatDot b b
  let T := flatDot a a
  let J := flatDot b a
  let A := flatDot c a
  let B := flatDot c b
  have hH : 0 < H := fk_diag_pos hb
  have e : flatDot (fkProj b a) (fkProj b a) = T - J / H * J := by
    rw [fk_gram, fk_comm a b]
  have he : (T - J / H * J) * H = T*H - J^2 := by
    field_simp [ne_of_gt hH] <;> ring
  have hg : J^2 < H*T := by
    have hh := mul_pos (fk_diag_pos hw) hH
    rw [e, he] at hh
    linarith only [hh]
  have hB : 0 < B^2 := by
    rcases lt_or_gt_of_ne (show B ≠ 0 from hc) with h | h
    · simpa only [pow_two] using mul_pos_of_neg_of_neg h h
    · simpa only [pow_two] using mul_pos h h
  have h₁ : (B*J)^2 < (H*A)^2 := calc
    _ = B^2 * J^2 := mul_pow _ _ _
    _ < B^2 * (H*T) := mul_lt_mul_of_pos_left hg hB
    _ = H * (B^2 * T) := by ring
    _ ≤ H * (A^2 * H) := mul_le_mul_of_nonneg_left hm hH.le
    _ = _ := by ring
  have heq : H*(B/H*J) = B*J := by field_simp [ne_of_gt hH] <;> ring
  have h₂ : (B/H*J)^2 < A^2 := by
    by_contra! h
    apply (not_le_of_gt h₁)
    calc
      _ = H^2 * A^2 := mul_pow _ _ _
      _ ≤ H^2 * (B/H*J)^2 := mul_le_mul_of_nonneg_left h (sq_nonneg H)
      _ = (H*(B/H*J))^2 := (mul_pow _ _ _).symm
      _ = _ := by rw [heq]
  rw [fk_adj, fk_left]
  change 0 < A * (A - B/H*J)
  nlinarith only [h₂, sq_nonneg (A - B/H*J)]

private theorem fk_same {a b : ℝ} (h : 0 < a*b) : vcG b = vcG a := by
  rcases mul_pos_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simp [vcG, thresholdSign, ne_of_gt ha, ne_of_gt hb, ha.le, hb.le]
  · simp [vcG, thresholdSign, ne_of_lt ha, ne_of_lt hb, not_le.mpr ha, not_le.mpr hb]

private theorem fk_scale_pos (a b : ℝ) (ha : 0 < a) : vcG (a*b) = vcG b := by
  rcases lt_trichotomy b 0 with hn | hz | hp
  · exact fk_same (mul_pos_of_neg_of_neg hn (mul_neg_of_pos_of_neg ha hn))
  · simp [hz]
  · exact fk_same (mul_pos hp (mul_pos ha hp))

-- Completeness of the signed-pivot search: the list has no real parameters,
-- and the replay sees only the Gram matrix, not the threshold coefficients.
theorem flatFlagReplay_complete {X ι : Type*} [Fintype X] [Fintype ι]
    (v : X → ι → ℝ) (c : ι → ℝ)
    (hn : ∀ x, flatDot (v x) (v x) ≠ 0 → flatDot c (v x) ≠ 0) :
    ∃ L : List (X × Bool), L.length ≤ Fintype.card X ∧
      ∀ x, flatFlagReplay L (fun a b => flatDot (v a) (v b)) x = vcG (flatDot c (v x)) := by
  classical
  let act (v : X → ι → ℝ) := Finset.univ.filter fun x => flatDot (v x) (v x) ≠ 0
  have aux (k : ℕ) : ∀ (v : X → ι → ℝ) (c : ι → ℝ), (act v).card ≤ k →
      (∀ x ∈ act v, flatDot c (v x) ≠ 0) →
      ∃ L : List (X × Bool), L.length ≤ k ∧
        ∀ x, flatFlagReplay L (fun a b => flatDot (v a) (v b)) x = vcG (flatDot c (v x)) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v c hk good
      by_cases hne : (act v).Nonempty
      · obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image (act v)
          (fun x => (flatDot c (v x))^2 / flatDot (v x) (v x)) hne
        have hz' : flatDot (v z) (v z) ≠ 0 := (Finset.mem_filter.mp hz).2
        let w (x : X) := fkProj (v z) (v x)
        have hwz (i : ι) : w z i = 0 := by simp [w, fkProj, hz']
        have sub : act w ⊆ (act v).erase z := by
          intro x hx
          have hx' : flatDot (w x) (w x) ≠ 0 := (Finset.mem_filter.mp hx).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · rintro rfl
            exact hx' (by simp [flatDot, hwz])
          · intro hh
            exact hx' (by simp [w, fkProj, flatDot, fk_zero hh])
        have lt : (act w).card < k := by
          have hle := Finset.card_le_card sub
          rw [Finset.card_erase_of_mem hz] at hle
          have hp := Finset.card_pos.mpr hne
          omega
        have stable (x : X) (hx : x ∈ act w) : 0 < flatDot c (v x) * flatDot c (w x) := by
          have hv := (Finset.mem_erase.mp (sub hx)).2
          have hv' : flatDot (v x) (v x) ≠ 0 := (Finset.mem_filter.mp hv).2
          exact fk_margin c (v z) (v x) hz' (good z hz)
            ((div_le_div_iff₀ (fk_diag_pos hz') (fk_diag_pos hv')).mp (hmin x hv))
            (Finset.mem_filter.mp hx).2
        obtain ⟨L, hlen, hL⟩ := ih (act w).card lt w c le_rfl (by
          intro x hx hh
          have hpos := stable x hx
          rw [hh, mul_zero] at hpos
          exact (lt_irrefl _) hpos)
        let B := flatDot c (v z) / flatDot (v z) (v z)
        have hB : B ≠ 0 := div_ne_zero (good z hz) hz'
        let s : Bool := decide (B < 0)
        let K (a b : X) := flatDot (v a) (v b)
        let K' (a b : X) := K a b - K a z / K z z * K z b
        have hg : K' = fun a b => flatDot (w a) (w b) := by
          funext a b
          exact (fk_gram (v z) (v a) (v b)).symm
        refine ⟨(z,s) :: L, by simp only [List.length_cons]; omega, ?_⟩
        intro x
        change (if K' x x = 0 then vcG (if s then -(K z x) else K z x)
          else flatFlagReplay L K' x) = _
        rw [hg]
        by_cases hh : flatDot (w x) (w x) = 0
        · have hzscore : flatDot c (w x) = 0 := by simp [flatDot, fk_zero hh]
          have he : flatDot c (w x) = flatDot c (v x) - B*K z x :=
            (fk_adj (v z) c (v x)).trans (fk_left (v z) c (v x))
          have hval := sub_eq_zero.mp (he.symm.trans hzscore)
          rw [if_pos hh, hval]
          rcases lt_or_gt_of_ne hB with hb | hb
          · simpa [s, hb] using (fk_scale_pos (-B) (-(K z x)) (neg_pos.mpr hb)).symm
          · simpa [s, not_lt.mpr hb.le] using (fk_scale_pos B (K z x) hb).symm
        · rw [if_neg hh, hL x]
          exact fk_same (stable x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
      · refine ⟨[], by simp, ?_⟩
        intro x
        have hh : flatDot (v x) (v x) = 0 := by
          by_contra h
          exact hne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        simp [flatFlagReplay, flatDot, fk_zero hh, vcG]
  exact aux (Fintype.card X) v c (Finset.card_le_univ _) fun x hx =>
    hn x (Finset.mem_filter.mp hx).2
```
