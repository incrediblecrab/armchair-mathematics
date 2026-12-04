```lean
theorem spectral_band_palette_chart
    {X I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (v : I → X → ℝ) (axis : J → I) (color : J → K) (lo hi : J → ℝ)
    (hpos : ∀ j, 0 < lo j) (hwidth : ∀ j, lo j ≤ hi j)
    (hcover : ∀ i x y, v i x ≠ v i y →
      ∃ j, axis j = i ∧ lo j ≤ |v i x - v i y| ∧ |v i x - v i y| ≤ hi j)
    (hsep : ∀ j t, j ≠ t → (axis j = axis t ∨ color j = color t) →
      128 * hi j ≤ lo t ∨ 128 * hi t ≤ lo j) :
    ∃ f : K → X → ℝ, ∀ x y,
      (1/5 : ℝ) * (∑ i, (v i x - v i y)^2) ≤ ∑ c, (f c x - f c y)^2 ∧
      (∑ c, (f c x - f c y)^2) ≤ 3 * ∑ i, (v i x - v i y)^2 := by
  classical
  have tri (a b c : ℝ) : |a-c| ≤ |a-b| + |b-c| := by
    simpa only [Real.dist_eq] using dist_triangle a b c
  -- Across an empty annulus the small-distance relation is an equivalence.
  have snap (p : X → ℝ) (r R : ℝ) (hr : 0 < r) (hR : 2*R < r)
      (gap : ∀ x y, |p x-p y| < r → |p x-p y| ≤ R) :
      ∃ s : X → ℝ, (∀ x, |p x-s x| ≤ R) ∧
        ∀ x y, |p x-p y| < r → s x = s y := by
    let N (x : X) : Set X := {z | |p z-p x| < r}
    let pick (A : Set X) (h : A.Nonempty) : X := h.choose
    have hn (x : X) : (N x).Nonempty := ⟨x, by simpa [N] using hr⟩
    refine ⟨fun x => p (pick (N x) (hn x)), ?_, ?_⟩
    · intro x
      have H : |p (pick (N x) (hn x))-p x| < r := (hn x).choose_spec
      exact gap _ _ (by rwa [abs_sub_comm])
    · intro x y hxy
      have sub (a b : X) (hab : |p a-p b| < r) : N a ⊆ N b := by
        intro z hz
        change |p z-p b| < r
        linarith only [tri (p z) (p a) (p b), gap z a hz, gap a b hab, hR]
      have he : N x = N y := Set.Subset.antisymm (sub x y hxy)
        (sub y x (by rwa [abs_sub_comm]))
      have key (A B : Set X) (ha : A.Nonempty) (hb : B.Nonempty) (e : A = B) :
          pick A ha = pick B hb := by subst B; rfl
      exact congrArg p (key _ _ _ _ he)
  -- A band digit has a genuine minimum nonzero increment, even between
  -- points in different coarse clusters. This is why the digit is rounded.
  have digit (j : J) : ∃ g : X → ℝ, ∀ x y,
      (g x = g y ∨ lo j / 8 ≤ |g x-g y|) ∧
      |g x-g y| ≤ 3 * hi j ∧
      |g x-g y| ≤ (5/4 : ℝ) * |v (axis j) x-v (axis j) y| ∧
      (lo j ≤ |v (axis j) x-v (axis j) y| →
       |v (axis j) x-v (axis j) y| ≤ hi j →
       (3/4 : ℝ) * |v (axis j) x-v (axis j) y| ≤ |g x-g y|) := by
    let p := v (axis j)
    have L := hpos j
    have W := hwidth j
    have bands (x y : X) :
        |p x-p y| ≤ lo j / 128 ∨
        (lo j ≤ |p x-p y| ∧ |p x-p y| ≤ hi j) ∨
        128 * hi j ≤ |p x-p y| := by
      by_cases he : p x = p y
      · left
        rw [he, sub_self, abs_zero]
        positivity
      obtain ⟨t, ha, hl, hu⟩ := hcover (axis j) x y he
      change lo t ≤ |p x-p y| at hl
      change |p x-p y| ≤ hi t at hu
      by_cases ht : t = j
      · subst t
        exact Or.inr (Or.inl ⟨hl, hu⟩)
      rcases hsep t j ht (Or.inl ha) with H | H
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (by linarith))
    obtain ⟨s, hs, hs'⟩ := snap p (lo j) (lo j/128) L (by linarith) (by
      intro x y H
      rcases bands x y with h | h | h
      · exact h
      · linarith [h.1]
      · linarith)
    obtain ⟨t, ht, ht'⟩ := snap p (4*hi j) (hi j) (by linarith) (by linarith) (by
      intro x y H
      rcases bands x y with h | h | h
      · linarith
      · exact h.2
      · linarith)
    let δ := lo j / 8
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let a (x : X) := s x - t x
    let z (x : X) : ℤ := ⌊a x / δ⌋
    let g (x : X) : ℝ := (z x : ℝ) * δ
    have round (x : X) : g x ≤ a x ∧ a x < g x + δ := by
      constructor
      · exact (le_div_iff₀ hδ).mp (Int.floor_le (a x / δ))
      · have H := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (a x / δ))
        simpa only [g, z, add_mul, one_mul] using H
    have mag (x : X) : |g x| ≤ 3 * hi j / 2 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hs x)
      obtain ⟨h₃,h₄⟩ := abs_le.mp (ht x)
      obtain ⟨q₁,q₂⟩ := round x
      dsimp only [a, δ] at q₁ q₂
      apply abs_le.mpr
      constructor <;> linarith
    refine ⟨g, ?_⟩
    intro x y
    have amp : |g x-g y| ≤ 3*hi j := by
      have H := tri (g x) 0 (g y)
      simp only [sub_zero, zero_sub, abs_neg] at H
      linarith only [H, mag x, mag y]
    have compare (H : |p x-p y| ≤ hi j) :
        |g x-g y| ≤ |p x-p y| + lo j/4 ∧
        |p x-p y| ≤ |g x-g y| + lo j/4 := by
      have T := ht' x y (by linarith)
      have E : |(g x-g y)-(p x-p y)| ≤ lo j/4 := by
        obtain ⟨h₁,h₂⟩ := abs_le.mp (hs x)
        obtain ⟨h₃,h₄⟩ := abs_le.mp (hs y)
        obtain ⟨q₁,q₂⟩ := round x
        obtain ⟨q₃,q₄⟩ := round y
        dsimp only [a, δ] at q₁ q₂ q₃ q₄
        rw [T] at q₁ q₂
        apply abs_le.mpr
        constructor <;> linarith
      have A := tri (g x-g y) (p x-p y) 0
      have B := tri (p x-p y) (g x-g y) 0
      rw [abs_sub_comm (p x-p y) (g x-g y)] at B
      simp only [sub_zero] at A B
      constructor <;> linarith only [A,B,E]
    refine ⟨?_, amp, ?_, ?_⟩
    · by_cases he : z x = z y
      · exact Or.inl (by simp only [g, he])
      right
      change δ ≤ |g x-g y|
      have H : z x + 1 ≤ z y ∨ z y + 1 ≤ z x := by omega
      rcases H with H | H
      · have C : (z x : ℝ) + 1 ≤ (z y : ℝ) := by exact_mod_cast H
        have M := mul_le_mul_of_nonneg_right C hδ.le
        have A := neg_le_abs (g x-g y)
        dsimp only [g] at A ⊢
        linarith only [M,A]
      · have C : (z y : ℝ) + 1 ≤ (z x : ℝ) := by exact_mod_cast H
        have M := mul_le_mul_of_nonneg_right C hδ.le
        have A := le_abs_self (g x-g y)
        dsimp only [g] at A ⊢
        linarith only [M,A]
    · change _ ≤ (5/4 : ℝ) * |p x-p y|
      rcases bands x y with H | H | H
      · have S := hs' x y (by linarith)
        have T := ht' x y (by linarith)
        have G : g x = g y := by simp only [g,z,a,S,T]
        rw [G, sub_self, abs_zero]
        positivity
      · linarith only [(compare H.2).1,H.1]
      · linarith only [amp,H,L,W]
    · change lo j ≤ |p x-p y| → |p x-p y| ≤ hi j → _
      intro h₁ h₂
      change (3/4 : ℝ) * |p x-p y| ≤ _
      linarith only [(compare h₂).2,h₁]
  choose d hd using digit
  -- Put geometrically separated increments in the order required by
  -- grid_color_energy, retaining both sums.
  have ordered {α : Type*} (A : Finset α) (w : α → ℝ)
      (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
        4*|w i| ≤ |w j| ∨ 4*|w j| ≤ |w i|) :
      ∃ l : List ℝ, l.Pairwise (fun a b => 4*|b| ≤ |a|) ∧
        (∀ t ∈ l, ∃ i ∈ A, w i = t) ∧
        l.sum = ∑ i ∈ A, w i ∧
        (l.map (fun x => x^2)).sum = ∑ i ∈ A, (w i)^2 := by
    induction A using Finset.strongInductionOn
    rename_i A ih
    by_cases hA : A.Nonempty
    · obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image A (fun i => |w i|) hA
      obtain ⟨l,hl,hmemb,hs,hq⟩ := ih (A.erase m) (Finset.erase_ssubset hm)
        (fun i hi j hj hij =>
          sep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
      refine ⟨w m :: l, List.pairwise_cons.mpr ⟨?_,hl⟩, ?_, ?_, ?_⟩
      · intro t htl
        obtain ⟨i,hi,rfl⟩ := hmemb t htl
        have hi' := Finset.mem_of_mem_erase hi
        rcases sep i hi' m hm (Finset.mem_erase.mp hi).1 with H | H
        · exact H
        · linarith only [H,hmax i hi',abs_nonneg (w i)]
      · intro t ht
        rcases List.mem_cons.mp ht with h | h
        · exact ⟨m,hm,h.symm⟩
        · obtain ⟨i,hi,e⟩ := hmemb t h
          exact ⟨i,Finset.mem_of_mem_erase hi,e⟩
      · simp only [List.sum_cons,hs]
        rw [add_comm,Finset.sum_erase_add _ _ hm]
      · simp only [List.map_cons,List.sum_cons,hq]
        rw [add_comm,Finset.sum_erase_add _ _ hm]
    · have he := Finset.not_nonempty_iff_eq_empty.mp hA
      subst A
      exact ⟨[], by simp⟩
  let A (i : I) := Finset.univ.filter (fun j => axis j = i)
  let B (c : K) := Finset.univ.filter (fun j => color j = c)
  let f (c : K) (x : X) := ∑ j ∈ B c, d j x
  refine ⟨f, ?_⟩
  intro x y
  let w (j : J) := d j x - d j y
  have sep (j t : J) (hne : j ≠ t) (h : axis j = axis t ∨ color j = color t) :
      4*|w j| ≤ |w t| ∨ 4*|w t| ≤ |w j| := by
    rcases (hd j x y).1 with e | L
    · exact Or.inl (by simp [w,e])
    rcases (hd t x y).1 with e | M
    · exact Or.inr (by simp [w,e])
    rcases hsep j t hne h with H | H
    · left
      dsimp only [w]
      linarith only [H,(hd j x y).2.1,M]
    · right
      dsimp only [w]
      linarith only [H,(hd t x y).2.1,L]
  have row (i : I) :
      (9/16 : ℝ)*(v i x-v i y)^2 ≤ ∑ j ∈ A i, (w j)^2 ∧
      (∑ j ∈ A i, (w j)^2) ≤ (5/3 : ℝ)*(v i x-v i y)^2 := by
    constructor
    · by_cases e : v i x = v i y
      · simpa [e] using
          (show 0 ≤ ∑ j ∈ A i, (w j)^2 from Finset.sum_nonneg fun j _ => sq_nonneg _)
      obtain ⟨j,ha,h₁,h₂⟩ := hcover i x y e
      have hj : j ∈ A i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
      have H := (hd j x y).2.2.2
      rw [ha] at H
      have Q := pow_le_pow_left₀ (by positivity : 0 ≤ (3/4 : ℝ)*|v i x-v i y|)
        (H h₁ h₂) 2
      change ((3/4 : ℝ)*|v i x-v i y|)^2 ≤ |w j|^2 at Q
      have T : (w j)^2 ≤ ∑ t ∈ A i, (w t)^2 :=
        Finset.single_le_sum (fun t _ => sq_nonneg (w t)) hj
      nlinarith only [Q,T,sq_abs (w j),sq_abs (v i x-v i y)]
    · obtain ⟨l,hl,hm,_,hq⟩ := ordered (A i) w (fun j hj t ht hne =>
        sep j t hne (Or.inl ((Finset.mem_filter.mp hj).2.trans
          (Finset.mem_filter.mp ht).2.symm)))
      have H := grid_color_energy l ((5/4 : ℝ)*|v i x-v i y|) (by positivity) hl (by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := hm z hz
        simpa only [w,(Finset.mem_filter.mp hj).2] using (hd j x y).2.2.1)
      rw [hq] at H
      nlinarith only [H.2.1,sq_abs (v i x-v i y)]
  have col (c : K) :
      (5/12 : ℝ)*(∑ j ∈ B c, (w j)^2) ≤ (f c x-f c y)^2 ∧
      (f c x-f c y)^2 ≤ (5/3 : ℝ)*(∑ j ∈ B c, (w j)^2) := by
    obtain ⟨l,hl,hm,hs,hq⟩ := ordered (B c) w (fun j hj t ht hne =>
      sep j t hne (Or.inr ((Finset.mem_filter.mp hj).2.trans
        (Finset.mem_filter.mp ht).2.symm)))
    have H := grid_color_energy l (∑ j ∈ B c, |w j|)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) hl (by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := hm z hz
        exact Finset.single_le_sum (fun t _ => abs_nonneg (w t)) hj)
    have he : f c x-f c y = ∑ j ∈ B c, w j := by simp only [f,w,Finset.sum_sub_distrib]
    rw [hs,hq] at H
    rw [he]
    exact H.2.2
  have fibers {α : Type*} [Fintype α] (π : J → α) (u : J → ℝ) :
      (∑ a, ∑ j ∈ Finset.univ.filter (fun t => π t = a), u j) = ∑ j, u j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have R₁ := Finset.sum_le_sum (s := Finset.univ) (fun (i : I) _ => (row i).1)
  have R₂ := Finset.sum_le_sum (s := Finset.univ) (fun (i : I) _ => (row i).2)
  have C₁ := Finset.sum_le_sum (s := Finset.univ) (fun (c : K) _ => (col c).1)
  have C₂ := Finset.sum_le_sum (s := Finset.univ) (fun (c : K) _ => (col c).2)
  simp only [A,B,← Finset.mul_sum,fibers] at R₁ R₂ C₁ C₂
  have N : 0 ≤ ∑ i, (v i x-v i y)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor <;> linarith only [R₁,R₂,C₁,C₂,N]
```
