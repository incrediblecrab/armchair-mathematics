```lean
private theorem palette_triangle (a b c : ℝ) : |a-c| ≤ |a-b| + |b-c| := by
  simpa only [Real.dist_eq] using dist_triangle a b c

private theorem palette_snap {X : Type*} (p : X → ℝ) (r R : ℝ)
    (hr : 0 < r) (hR : 2*R < r)
    (gap : ∀ x y, |p x-p y| < r → |p x-p y| ≤ R) :
    ∃ s : X → ℝ, (∀ x, |p x-s x| ≤ R) ∧
      ∀ x y, |p x-p y| < r → s x = s y := by
  classical
  let N (x : X) : Set X := {z | |p z-p x| < r}
  let pick (A : Set X) (h : A.Nonempty) : X := h.choose
  have hn (x : X) : (N x).Nonempty := ⟨x, by simpa [N] using hr⟩
  refine ⟨fun x => p (pick (N x) (hn x)), ?_, ?_⟩
  · intro x
    have H : |p (pick (N x) (hn x))-p x| < r := (hn x).choose_spec
    apply gap
    rwa [abs_sub_comm]
  · intro x y hxy
    have sub (a b : X) (hab : |p a-p b| < r) : N a ⊆ N b := by
      intro z hz
      change |p z-p b| < r
      linarith only [palette_triangle (p z) (p a) (p b), gap z a hz, gap a b hab, hR]
    have he : N x = N y := Set.Subset.antisymm (sub x y hxy)
      (sub y x (by rwa [abs_sub_comm]))
    have key (A B : Set X) (ha : A.Nonempty) (hb : B.Nonempty) (e : A = B) :
        pick A ha = pick B hb := by subst B; rfl
    exact congrArg p (key _ _ _ _ he)

set_option maxHeartbeats 1200000 in
private theorem palette_digit {X : Type*} (p : X → ℝ) (L U : ℝ)
    (hL : 0 < L) (hLU : L ≤ U)
    (bands : ∀ x y, |p x-p y| ≤ L/128 ∨
      (L ≤ |p x-p y| ∧ |p x-p y| ≤ U) ∨ 128*U ≤ |p x-p y|) :
    ∃ g : X → ℝ, ∀ x y,
      (g x = g y ∨ L/8 ≤ |g x-g y|) ∧
      |g x-g y| ≤ 3*U ∧
      |g x-g y| ≤ (5/4 : ℝ)*|p x-p y| ∧
      (L ≤ |p x-p y| → |p x-p y| ≤ U →
        (3/4 : ℝ)*|p x-p y| ≤ |g x-g y|) := by
  classical
  obtain ⟨s, hs, hs'⟩ := palette_snap p L (L/128) hL (by linarith) (by
    intro x y H
    rcases bands x y with h | h | h
    · exact h
    · linarith only [h.1,H]
    · linarith only [h,H,hL,hLU])
  obtain ⟨t, ht, ht'⟩ := palette_snap p (4*U) U (by linarith) (by linarith) (by
    intro x y H
    rcases bands x y with h | h | h
    · linarith only [h,hLU,hL]
    · exact h.2
    · linarith only [h,H,hL,hLU])
  let δ : ℝ := L/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ = L/8 := rfl
  let z (x : X) : ℤ := ⌊(s x - t x) / δ⌋
  let g (x : X) : ℝ := (z x : ℝ)*δ
  have round (x : X) : g x ≤ s x-t x ∧ s x-t x < g x + δ := by
    constructor
    · exact (le_div_iff₀ hδ).mp (Int.floor_le ((s x-t x)/δ))
    · have hh : (s x-t x)/δ < (z x : ℝ) + 1 := Int.lt_floor_add_one _
      have hh' := (div_lt_iff₀ hδ).mp hh
      simpa only [g, add_mul, one_mul] using hh'
  have mag (x : X) : |g x| ≤ 3*U/2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hs x)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (ht x)
    obtain ⟨q₁,q₂⟩ := round x
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,h₃,h₄,q₁,q₂,hLU,hL,hδeq]
  refine ⟨g, ?_⟩
  intro x y
  have amp : |g x-g y| ≤ 3*U := by
    have H := palette_triangle (g x) 0 (g y)
    simp only [sub_zero, zero_sub, abs_neg] at H
    linarith only [H, mag x, mag y]
  have compare (H : |p x-p y| ≤ U) :
      |g x-g y| ≤ |p x-p y| + L/4 ∧ |p x-p y| ≤ |g x-g y| + L/4 := by
    have T := ht' x y (by linarith only [H,hL,hLU])
    have E : |(g x-g y)-(p x-p y)| ≤ L/4 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hs x)
      obtain ⟨h₃,h₄⟩ := abs_le.mp (hs y)
      obtain ⟨q₁,q₂⟩ := round x
      obtain ⟨q₃,q₄⟩ := round y
      rw [T] at q₁ q₂
      apply abs_le.mpr
      constructor <;> linarith only [h₁,h₂,h₃,h₄,q₁,q₂,q₃,q₄,hδeq,hL]
    have A := palette_triangle (g x-g y) (p x-p y) 0
    have B := palette_triangle (p x-p y) (g x-g y) 0
    rw [abs_sub_comm (p x-p y) (g x-g y)] at B
    simp only [sub_zero] at A B
    constructor <;> linarith only [A,B,E]
  refine ⟨?_, amp, ?_, ?_⟩
  · by_cases he : z x = z y
    · exact Or.inl (by simp only [g,he])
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
  · rcases bands x y with H | H | H
    · have S := hs' x y (by linarith only [H,hL])
      have T := ht' x y (by linarith only [H,hL,hLU])
      have Z : z x = z y := by simp only [z,S,T]
      simp only [g,Z,sub_self,abs_zero]
      positivity
    · linarith only [(compare H.2).1,H.1]
    · linarith only [amp,H,hL,hLU]
  · intro h₁ h₂
    linarith only [(compare h₂).2,h₁]

private theorem palette_ordered {α : Type*} (A : Finset α) (w : α → ℝ)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      4*|w i| ≤ |w j| ∨ 4*|w j| ≤ |w i|) :
    ∃ l : List ℝ, l.Pairwise (fun a b => 4*|b| ≤ |a|) ∧
      (∀ t ∈ l, ∃ i ∈ A, w i = t) ∧
      l.sum = ∑ i ∈ A, w i ∧
      (l.map (fun x => x^2)).sum = ∑ i ∈ A, (w i)^2 := by
  classical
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
      have hi' : i ∈ A := Finset.mem_of_mem_erase hi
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

private theorem palette_energy {α : Type*} (A : Finset α) (w : α → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      4*|w i| ≤ |w j| ∨ 4*|w j| ≤ |w i|)
    (bound : ∀ i ∈ A, |w i| ≤ M) :
    (∑ i ∈ A, (w i)^2) ≤ (16/15 : ℝ)*M^2 ∧
    (5/12 : ℝ)*(∑ i ∈ A, (w i)^2) ≤ (∑ i ∈ A, w i)^2 ∧
    (∑ i ∈ A, w i)^2 ≤ (5/3 : ℝ)*(∑ i ∈ A, (w i)^2) := by
  obtain ⟨l,hl,hm,hs,hq⟩ := palette_ordered A w sep
  have H := grid_color_energy l M hM hl (by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := hm z hz
    exact bound i hi)
  rw [hs,hq] at H
  exact H.2

private theorem palette_fibers {J α : Type*} [Fintype J] [Fintype α] [DecidableEq α]
    (π : J → α) (u : J → ℝ) :
    (∑ a, ∑ j ∈ Finset.univ.filter (fun t => π t = a), u j) = ∑ j, u j := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

set_option maxHeartbeats 1500000 in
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
  have bands (j : J) (x y : X) :
      |v (axis j) x-v (axis j) y| ≤ lo j / 128 ∨
      (lo j ≤ |v (axis j) x-v (axis j) y| ∧ |v (axis j) x-v (axis j) y| ≤ hi j) ∨
      128*hi j ≤ |v (axis j) x-v (axis j) y| := by
    by_cases he : v (axis j) x = v (axis j) y
    · left
      rw [he,sub_self,abs_zero]
      exact div_nonneg (hpos j).le (by norm_num)
    obtain ⟨t, ha, hl, hu⟩ := hcover (axis j) x y he
    by_cases ht : t = j
    · subst t
      exact Or.inr (Or.inl ⟨hl,hu⟩)
    rcases hsep t j ht (Or.inl ha) with H | H
    · exact Or.inl (by linarith only [H,hu])
    · exact Or.inr (Or.inr (by linarith only [H,hl]))
  choose d hd using fun j => palette_digit (v (axis j)) (lo j) (hi j)
    (hpos j) (hwidth j) (bands j)
  let A (i : I) : Finset J := Finset.univ.filter (fun j => axis j = i)
  let B (c : K) : Finset J := Finset.univ.filter (fun j => color j = c)
  have memA (i : I) (j : J) : j ∈ A i ↔ axis j = i := by simp [A]
  have memB (c : K) (j : J) : j ∈ B c ↔ color j = c := by simp [B]
  let f (c : K) (x : X) := ∑ j ∈ B c, d j x
  refine ⟨f, ?_⟩
  intro x y
  let w (j : J) := d j x - d j y
  have sep (j t : J) (hne : j ≠ t) (h : axis j = axis t ∨ color j = color t) :
      4*|w j| ≤ |w t| ∨ 4*|w t| ≤ |w j| := by
    rcases (hd j x y).1 with e | L
    · left
      have E : w j = 0 := sub_eq_zero.mpr e
      rw [E,abs_zero,mul_zero]
      exact abs_nonneg _
    rcases (hd t x y).1 with e | M
    · right
      have E : w t = 0 := sub_eq_zero.mpr e
      rw [E,abs_zero,mul_zero]
      exact abs_nonneg _
    rcases hsep j t hne h with H | H
    · left
      change 4*|d j x-d j y| ≤ |d t x-d t y|
      linarith only [H,(hd j x y).2.1,M,hpos j,hwidth j]
    · right
      change 4*|d t x-d t y| ≤ |d j x-d j y|
      linarith only [H,(hd t x y).2.1,L,hpos t,hwidth t]
  have row (i : I) :
      (9/16 : ℝ)*(v i x-v i y)^2 ≤ ∑ j ∈ A i, (w j)^2 ∧
      (∑ j ∈ A i, (w j)^2) ≤ (5/3 : ℝ)*(v i x-v i y)^2 := by
    constructor
    · by_cases e : v i x = v i y
      · simpa [e] using
          (show 0 ≤ ∑ j ∈ A i, (w j)^2 from Finset.sum_nonneg fun j _ => sq_nonneg _)
      obtain ⟨j,ha,h₁,h₂⟩ := hcover i x y e
      have hj := (memA i j).mpr ha
      have H := (hd j x y).2.2.2
      rw [ha] at H
      have Q := pow_le_pow_left₀ (by positivity : 0 ≤ (3/4 : ℝ)*|v i x-v i y|)
        (H h₁ h₂) 2
      change ((3/4 : ℝ)*|v i x-v i y|)^2 ≤ |w j|^2 at Q
      have T : (w j)^2 ≤ ∑ t ∈ A i, (w t)^2 :=
        Finset.single_le_sum (fun t _ => sq_nonneg (w t)) hj
      nlinarith only [Q,T,sq_abs (w j),sq_abs (v i x-v i y)]
    · have H := palette_energy (A i) w ((5/4 : ℝ)*|v i x-v i y|) (by positivity)
        (fun j hj t ht hne => sep j t hne
          (Or.inl (Eq.trans ((memA i j).mp hj) ((memA i t).mp ht).symm))) (by
          intro j hj
          have ha : axis j = i := (memA i j).mp hj
          simpa only [w,ha] using (hd j x y).2.2.1)
      nlinarith only [H.1,sq_abs (v i x-v i y)]
  have col (c : K) :
      (5/12 : ℝ)*(∑ j ∈ B c, (w j)^2) ≤ (f c x-f c y)^2 ∧
      (f c x-f c y)^2 ≤ (5/3 : ℝ)*(∑ j ∈ B c, (w j)^2) := by
    have H := palette_energy (B c) w (∑ j ∈ B c, |w j|)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun j hj t ht hne => sep j t hne
        (Or.inr (Eq.trans ((memB c j).mp hj) ((memB c t).mp ht).symm)))
      (fun j hj => Finset.single_le_sum (fun t _ => abs_nonneg (w t)) hj)
    simpa only [f,w,Finset.sum_sub_distrib] using H.2
  have axes : (∑ i, ∑ j ∈ A i, (w j)^2) = ∑ j, (w j)^2 :=
    palette_fibers axis (fun j => (w j)^2)
  have colors : (∑ c, ∑ j ∈ B c, (w j)^2) = ∑ j, (w j)^2 :=
    palette_fibers color (fun j => (w j)^2)
  have R₁ := Finset.sum_le_sum (s := Finset.univ) (fun (i : I) _ => (row i).1)
  have R₂ := Finset.sum_le_sum (s := Finset.univ) (fun (i : I) _ => (row i).2)
  have C₁ := Finset.sum_le_sum (s := Finset.univ) (fun (c : K) _ => (col c).1)
  have C₂ := Finset.sum_le_sum (s := Finset.univ) (fun (c : K) _ => (col c).2)
  simp only [← Finset.mul_sum] at R₁ R₂ C₁ C₂
  rw [axes] at R₁ R₂
  rw [colors] at C₁ C₂
  have N : 0 ≤ ∑ i, (v i x-v i y)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor <;> linarith only [R₁,R₂,C₁,C₂,N]

-- Cut a finite positive spectrum after each gap larger than a factor of 128.
-- Every scale in an expanded band has a witness in the original spectrum.
private theorem palette_spectrum_bands (T : Finset ℝ) (hp : ∀ s ∈ T, 0 < s) :
    ∃ (E : Finset ℝ) (lo : ↥E → ℝ),
      (∀ j, 0 < lo j ∧ lo j ≤ (j : ℝ)) ∧
      (∀ s ∈ T, ∃ j : E, lo j ≤ s ∧ s ≤ (j : ℝ)) ∧
      (∀ j k : E, (j : ℝ) < (k : ℝ) → 128*(j : ℝ) < lo k) ∧
      (∀ (j : E) (q : ℝ), lo j ≤ q → q ≤ 128*(j : ℝ) →
        ∃ s ∈ T, s ≤ q ∧ q ≤ 128*s) := by
  classical
  let E := T.filter (fun u => ∀ s ∈ T, u < s → 128*u < s)
  have memE (u : ℝ) : u ∈ E ↔ u ∈ T ∧ ∀ s ∈ T, u < s → 128*u < s :=
    Finset.mem_filter
  let G (j : E) := T.filter (fun s => s ≤ (j : ℝ) ∧ ∀ e ∈ E, e < (j : ℝ) → e < s)
  have memG (j : E) (s : ℝ) : s ∈ G j ↔
      s ∈ T ∧ s ≤ (j : ℝ) ∧ ∀ e ∈ E, e < (j : ℝ) → e < s :=
    Finset.mem_filter
  have hG (j : E) : (G j).Nonempty :=
    ⟨j, (memG j j).mpr ⟨((memE j).mp j.property).1, le_rfl, fun _ _ h => h⟩⟩
  let lo (j : E) := (G j).min' (hG j)
  have hlo (j : E) := (memG j (lo j)).mp (Finset.min'_mem (G j) (hG j))
  refine ⟨E, lo, fun j => ⟨hp _ (hlo j).1, (hlo j).2.1⟩, ?_, ?_, ?_⟩
  · intro s hs
    let t := T.max' ⟨s,hs⟩
    have ht : t ∈ E := (memE t).mpr ⟨Finset.max'_mem T _, by
      intro u hu htu
      exact False.elim ((not_lt_of_ge (Finset.le_max' T u hu)) htu)⟩
    let F := E.filter (fun e => s ≤ e)
    have hf : F.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, Finset.le_max' T s hs⟩⟩
    let m := F.min' hf
    have hm : m ∈ E ∧ s ≤ m :=
      (show m ∈ F ↔ m ∈ E ∧ s ≤ m from Finset.mem_filter).mp (Finset.min'_mem F hf)
    let j : E := ⟨m,hm.1⟩
    have hg : s ∈ G j := (memG j s).mpr ⟨hs,hm.2,by
      intro e he hej
      by_contra hn
      have heF : e ∈ F := Finset.mem_filter.mpr ⟨he, le_of_not_gt hn⟩
      exact (not_lt_of_ge (Finset.min'_le F e heF)) hej⟩
    exact ⟨j, Finset.min'_le (G j) s hg, hm.2⟩
  · intro j k hjk
    exact ((memE j).mp j.property).2 _ (hlo k).1 ((hlo k).2.2 j j.property hjk)
  · intro j q h₁ h₂
    by_cases hu : (j : ℝ) ≤ q
    · exact ⟨j, ((memE j).mp j.property).1, hu, h₂⟩
    let F := T.filter (fun s => s ≤ q)
    have hF : lo j ∈ F := Finset.mem_filter.mpr ⟨(hlo j).1,h₁⟩
    let z := F.max' ⟨_,hF⟩
    have hz : z ∈ T ∧ z ≤ q :=
      (show z ∈ F ↔ z ∈ T ∧ z ≤ q from Finset.mem_filter).mp (Finset.max'_mem F _)
    refine ⟨z,hz.1,hz.2,?_⟩
    by_contra! hbad
    have he : z ∈ E := (memE z).mpr ⟨hz.1,by
      intro w hw hzw
      by_cases hwq : w ≤ q
      · have hwF : w ∈ F := Finset.mem_filter.mpr ⟨hw,hwq⟩
        exact False.elim ((not_lt_of_ge (Finset.le_max' F w hwF)) hzw)
      · exact lt_trans hbad (lt_of_not_ge hwq)⟩
    have zl := (hlo j).2.2 z he (lt_of_le_of_lt hz.2 (lt_of_not_ge hu))
    exact (not_lt_of_ge (Finset.le_max' F (lo j) hF)) zl

private theorem palette_color_intervals {J : Type*} [Fintype J]
    (lo hi : J → ℝ) (n : ℕ)
    (cap : ∀ (m : J) (A : Finset J),
      (∀ t ∈ A, lo t ≤ lo m ∧ lo m ≤ 128*hi t) → A.card ≤ n) :
    ∃ C : J → Fin (n+1), ∀ j t, j ≠ t → C j = C t →
      128*hi j ≤ lo t ∨ 128*hi t ≤ lo j := by
  classical
  have aux (A : Finset J) : ∃ C : J → Fin (n+1),
      ∀ j ∈ A, ∀ t ∈ A, j ≠ t → C j = C t → 128*hi j ≤ lo t ∨ 128*hi t ≤ lo j := by
    induction A using Finset.strongInductionOn
    rename_i A ih
    by_cases hA : A.Nonempty
    · obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image A lo hA
      obtain ⟨old,hold⟩ := ih (A.erase m) (Finset.erase_ssubset hm)
      let V := (A.erase m).filter (fun t => lo m ≤ 128*hi t)
      have memV (t : J) : t ∈ V ↔ t ∈ A.erase m ∧ lo m ≤ 128*hi t := Finset.mem_filter
      have hV := cap m V (by
        intro t ht
        obtain ⟨ha,hb⟩ := (memV t).mp ht
        exact ⟨hmax t (Finset.mem_of_mem_erase ha),hb⟩)
      have hb : (V.image old).card ≤ n := Finset.card_image_le.trans hV
      obtain ⟨c,hc⟩ : ∃ c : Fin (n+1), c ∉ V.image old := by
        by_contra hno
        have sub : (Finset.univ : Finset (Fin (n+1))) ⊆ V.image old := by
          intro c _
          by_contra h
          exact hno ⟨c,h⟩
        have hcard := Finset.card_le_card sub
        simp only [Finset.card_univ, Fintype.card_fin] at hcard
        omega
      let C (j : J) := if j = m then c else old j
      have chk (j : J) (hj : j ∈ A) (hne : j ≠ m) (he : c = old j) :
          128*hi j ≤ lo m := by
        by_contra! h
        have hjV := (memV j).mpr ⟨Finset.mem_erase.mpr ⟨hne,hj⟩,h.le⟩
        apply hc
        rw [he]
        exact Finset.mem_image_of_mem old hjV
      refine ⟨C, ?_⟩
      intro j hj t ht hne he
      by_cases hjm : j = m
      · subst j
        have htm : t ≠ m := Ne.symm hne
        exact Or.inr (chk t ht htm (by simpa only [C,if_pos rfl,if_neg htm] using he))
      by_cases htm : t = m
      · subst t
        exact Or.inl (chk j hj hjm (by simpa only [C,if_pos rfl,if_neg hjm] using he.symm))
      exact hold j (Finset.mem_erase.mpr ⟨hjm,hj⟩) t (Finset.mem_erase.mpr ⟨htm,ht⟩)
        hne (by simpa only [C,if_neg hjm,if_neg htm] using he)
    · exact ⟨fun _ => 0, fun j hj => False.elim (hA ⟨j,hj⟩)⟩
  obtain ⟨C,hC⟩ := aux Finset.univ
  exact ⟨C,fun j t => hC j (Finset.mem_univ j) t (Finset.mem_univ t)⟩

-- The dimension depends only on the largest number of axes with a
-- realized increment in a common [q/128,q], not on the number of scales.
set_option maxHeartbeats 1000000 in
theorem spectral_multiplicity_chart {X I : Type*} [Fintype I]
    (v : I → X → ℝ) (T : I → Finset ℝ) (n : ℕ)
    (hp : ∀ i, ∀ s ∈ T i, 0 < s)
    (hT : ∀ i x y, v i x ≠ v i y → |v i x-v i y| ∈ T i)
    (cap : ∀ q : ℝ, 0 < q → ∀ A : Finset I,
      (∀ i ∈ A, ∃ s ∈ T i, s ≤ q ∧ q ≤ 128*s) → A.card ≤ n) :
    ∃ f : Fin (n+1) → X → ℝ, ∀ x y,
      (1/5 : ℝ) * (∑ i, (v i x-v i y)^2) ≤ ∑ c, (f c x-f c y)^2 ∧
      (∑ c, (f c x-f c y)^2) ≤ 3 * ∑ i, (v i x-v i y)^2 := by
  classical
  choose E lower hw cover apart witness using fun i => palette_spectrum_bands (T i) (hp i)
  let J := Σ i : I, ↥(E i)
  let axis (j : J) : I := j.1
  let lo (j : J) : ℝ := lower j.1 j.2
  let hi (j : J) : ℝ := j.2.val
  have different (j t : J) (hne : j ≠ t) (he : axis j = axis t) :
      128*hi j < lo t ∨ 128*hi t < lo j := by
    rcases j with ⟨i,u⟩
    rcases t with ⟨k,w⟩
    change i = k at he
    subst k
    have hval : u.val ≠ w.val := by
      intro h
      have eu : u = w := Subtype.ext h
      exact hne (by cases eu; rfl)
    rcases lt_or_gt_of_ne hval with h | h
    · exact Or.inl (apart i u w h)
    · exact Or.inr (apart i w u h)
  have localCap (m : J) (A : Finset J)
      (hall : ∀ t ∈ A, lo t ≤ lo m ∧ lo m ≤ 128*hi t) : A.card ≤ n := by
    have inj : Set.InjOn axis (A : Set J) := by
      intro j hj t ht he
      by_contra hne
      rcases different j t hne he with h | h
      · exact (not_lt_of_ge ((hall t ht).1.trans (hall j hj).2)) h
      · exact (not_lt_of_ge ((hall j hj).1.trans (hall t ht).2)) h
    have hc : (A.image axis).card = A.card := by
      first | exact Finset.card_image_of_injOn inj | exact Finset.card_image_iff.mpr inj
    rw [← hc]
    apply cap (lo m) (hw m.1 m.2).1
    intro i hi'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi'
    exact witness j.1 j.2 (lo m) (hall j hj).1 (hall j hj).2
  obtain ⟨C,hC⟩ := palette_color_intervals lo hi n localCap
  refine spectral_band_palette_chart v axis C lo hi
    (fun j => (hw j.1 j.2).1) (fun j => (hw j.1 j.2).2) ?_ ?_
  · intro i x y he
    obtain ⟨u,hl,hr⟩ := cover i _ (hT i x y he)
    exact ⟨(⟨i,u⟩ : J),rfl,hl,hr⟩
  · intro j t hne h
    rcases h with ha | hc
    · rcases different j t hne ha with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    · exact hC j t hne hc
```
