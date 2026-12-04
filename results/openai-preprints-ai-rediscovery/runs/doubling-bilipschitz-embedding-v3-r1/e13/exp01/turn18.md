```lean
namespace BoxFaceStep

noncomputable section

def Chart (X I : Type*) [PseudoMetricSpace X] (K : ℝ) : Prop :=
  ∃ g : I → X → ℝ, (∀ i x y, |g i x - g i y| ≤ dist x y) ∧
    ∀ x y, ∃ i, dist x y ≤ K * |g i x - g i y|

def Nets (X J : Type*) [PseudoMetricSpace X] (Q : ℝ) : Prop :=
  ∀ r : X → ℝ, (∀ x, 0 ≤ r x) → (∀ x y, 128 * |r x - r y| ≤ dist x y) →
    ∃ C : Finset X, (∀ c ∈ C, 0 < r c) ∧
      (∀ x, 0 < r x → ∃ c ∈ C, dist x c ≤ 2*r x) ∧
      ∃ col : X → J, ∀ c ∈ C, ∀ e ∈ C, c ≠ e → col c = col e →
        Q * min (r c) (r e) ≤ dist c e

def BallChart {X : Type*} [PseudoMetricSpace X] (L : Type*) (c : X) (h K : ℝ) : Prop :=
  ∃ F : L → X → ℝ,
    (∀ l x y, dist x c < h → dist y c < h → |F l x - F l y| ≤ dist x y) ∧
    ∀ x y, dist x c < h → dist y c < h → ∃ l, dist x y ≤ K * |F l x - F l y|

abbrev Ix (I J L : Type*) := Unit ⊕ (I ⊕ (J ⊕ (J × L)))

theorem envelope {X T : Type*} [PseudoMetricSpace X]
    (p : T → X) (v : T → ℝ) (hv : ∀ s t, |v s - v t| ≤ dist (p s) (p t)) :
    ∃ g : X → ℝ, (∀ x y, |g x - g y| ≤ dist x y) ∧ (∀ t, g (p t) = v t) ∧
      ∀ x L, Nonempty T → (∀ t, L ≤ v t + dist x (p t)) → L ≤ g x := by
  classical
  by_cases hn : Nonempty T
  · obtain ⟨o⟩ := hn
    let V (x : X) := Set.range (fun t => v t + dist x (p t))
    have ne (x : X) : (V x).Nonempty := ⟨_, o, rfl⟩
    have bd (x : X) : BddBelow (V x) := by
      refine ⟨v o - dist (p o) x, ?_⟩
      rintro _ ⟨t, rfl⟩
      linarith [le_abs_self (v o-v t), hv o t, dist_triangle (p o) x (p t)]
    let g (x : X) := sInf (V x)
    have upper (x : X) (t : T) : g x ≤ v t + dist x (p t) := csInf_le (bd x) ⟨t,rfl⟩
    have lower (x : X) (L : ℝ) (h : ∀ t, L ≤ v t + dist x (p t)) : L ≤ g x := by
      apply le_csInf (ne x)
      rintro _ ⟨t,rfl⟩
      exact h t
    have one (x y : X) : g x - g y ≤ dist x y := by
      have H := lower y (g x-dist x y) (fun t => by
        linarith [upper x t, dist_triangle x y (p t)])
      linarith
    refine ⟨g, ?_, ?_, fun x L _ => lower x L⟩
    · intro x y
      exact abs_le.mpr ⟨by linarith [one y x, dist_comm y x], one x y⟩
    · intro t
      apply le_antisymm
      · simpa using upper (p t) t
      · apply lower
        intro s
        linarith [hv t s, le_abs_self (v t - v s)]
  · exact ⟨fun _ => 0, fun _ _ => by simp, fun t => (hn ⟨t⟩).elim,
      fun _ _ H => (hn H).elim⟩

theorem whitney_with_centers {X C I J L : Type*} [PseudoMetricSpace X]
    (K : ℝ) (hK : 1 ≤ K) (U : ℝ) (hU : U = 1024*(K+1))
    (r : X → ℝ) (hr : ∀ x, 0 ≤ r x)
    (slow : ∀ x y, 128*|r x-r y| ≤ dist x y)
    (a : X → X) (ha : ∀ x, dist x (a x) ≤ 128*r x)
    (B : I → X → ℝ) (blip : ∀ i x y, |B i x-B i y| ≤ dist x y)
    (base : ∀ x y, ∃ i, dist (a x) (a y) ≤ K*|B i (a x)-B i (a y)|)
    (p : C → X) (col : C → J)
    (cover : ∀ x, 0 < r x → ∃ c, dist x (p c) ≤ 2*r x)
    (sep : ∀ c e, c ≠ e → col c = col e →
      (2*(U+8))*min (r (p c)) (r (p e)) ≤ dist (p c) (p e))
    (F : C → L → X → ℝ)
    (flip' : ∀ c l x y, dist x (p c) ≤ 16*r (p c) → dist y (p c) ≤ 16*r (p c) →
      |F c l x-F c l y| ≤ dist x y)
    (flocal : ∀ c x y, dist x (p c) ≤ 16*r (p c) → dist y (p c) ≤ 16*r (p c) →
      ∃ l, dist x y ≤ (K+1)*|F c l x-F c l y|) :
    Chart X (Ix I J L) U := by
  classical
  have upos : 0 ≤ U := by linarith
  let R (c : C) := 16*r (p c)
  have disjoint (c e : C) (hne : c ≠ e) (hcol : col c = col e) :
      2*(R c+R e) ≤ dist (p c) (p e) := by
    have H := (mul_le_mul_of_nonneg_right (show (128:ℝ) ≤ 2*(U+8) by linarith)
      (le_min (hr (p c)) (hr (p e)))).trans (sep c e hne hcol)
    have S := slow (p c) (p e)
    dsimp [R]
    rcases le_total (r (p c)) (r (p e)) with h | h
    · rw [min_eq_left h] at H
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at S
      linarith
    · rw [min_eq_right h] at H
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at S
      linarith
  let V (c : C) (l : L) (x : X) := F c l x-F c l (p c)
  have size (c : C) (l : L) (x : X) (hx : dist x (p c) ≤ R c) : |V c l x| ≤ R c :=
    (flip' c l x (p c) hx (by rw [dist_self]; exact mul_nonneg (by norm_num) (hr _))).trans hx
  have extendCore (j : J) (l : L) : ∃ g : X → ℝ,
      (∀ x y, |g x-g y| ≤ dist x y) ∧
      ∀ c, col c = j → ∀ x, dist x (p c) ≤ R c → g x = V c l x := by
    let T := {t : C × X // col t.1 = j ∧ dist t.2 (p t.1) ≤ R t.1}
    let pos (t : T) := t.val.2
    let v (t : T) := V t.val.1 l t.val.2
    have ctrl (t u : T) : |v t-v u| ≤ dist (pos t) (pos u) := by
      obtain ⟨⟨c,x⟩, hc, hx⟩ := t
      obtain ⟨⟨e,y⟩, he, hy⟩ := u
      change |V c l x-V e l y| ≤ dist x y
      by_cases h : c = e
      · subst e
        simpa only [V, sub_sub_sub_cancel_right] using flip' c l x y hx hy
      · have ht := dist_triangle (p c) x (p e)
        rw [dist_comm (p c) x] at ht
        calc
          _ ≤ |V c l x| + |V e l y| := by
            simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (V c l x) (-V e l y)
          _ ≤ R c+R e := add_le_add (size c l x hx) (size e l y hy)
          _ ≤ _ := by linarith only [disjoint c e h (hc.trans he.symm), ht,
              dist_triangle x y (p e), hx, hy]
    obtain ⟨g, hg, eqg, _⟩ := envelope pos v ctrl
    exact ⟨g, hg, fun c hc x hx => eqg ⟨(c,x), hc, hx⟩⟩
  choose H hH fixH using extendCore
  let T (j : J) := {c : C // col c = j}
  have colorFn (j : J) := envelope (fun t : T j => p t.val) (fun _ => (0:ℝ))
    (fun s t => by simp)
  choose D hD zeroD lowD using colorFn
  let G : Ix I J L → X → ℝ :=
    Sum.elim (fun _ => r) (Sum.elim B (Sum.elim D (fun t => H t.1 t.2)))
  have lip (i : Ix I J L) (x y : X) : |G i x-G i y| ≤ dist x y := by
    rcases i with t | i
    · change |r x-r y| ≤ dist x y
      linarith only [slow x y, abs_nonneg (r x-r y)]
    rcases i with i | i
    · exact blip i x y
    rcases i with j | ⟨j,l⟩
    · exact hD j x y
    · exact hH j l x y
  have ordered (x y : X) (hxy : r x ≤ r y) : ∃ i, dist x y ≤ U*|G i x-G i y| := by
    by_cases hfar : U*r x ≤ dist x y
    · by_cases hg : dist x y ≤ U*|r x-r y|
      · exact ⟨Sum.inl (), hg⟩
      obtain ⟨i, hi⟩ := base x y
      refine ⟨Sum.inr (Sum.inl i), ?_⟩
      change dist x y ≤ U*|B i x-B i y|
      have het : r y-r x ≤ |r x-r y| := by
        simpa only [abs_sub_comm (r y) (r x)] using le_abs_self (r y-r x)
      have budget : 2*((K+1)*(128*r x+128*r y)) ≤ dist x y := by
        rw [hU] at hfar hg
        nlinarith only [hfar, lt_of_not_ge hg,
          mul_le_mul_of_nonneg_left het (show 0 ≤ K+1 by linarith),
          dist_nonneg (x := x) (y := y)]
      have t := dist_triangle (a x) (a y) y
      rw [dist_comm (a y) y] at t
      have dom : dist x y ≤ dist (a x) (a y)+128*r x+128*r y := by
        linarith only [t, dist_triangle x (a x) y, ha x, ha y]
      have image : |B i (a x)-B i (a y)| ≤ 128*r x+|B i x-B i y|+128*r y := by
        have t₁ := dist_triangle (B i (a x)) (B i x) (B i (a y))
        rw [dist_comm (B i (a x)) (B i x)] at t₁
        have t₂ := dist_triangle (B i x) (B i y) (B i (a y))
        simp only [Real.dist_eq] at t₁ t₂
        linarith only [t₁,t₂,blip i x (a x),blip i y (a y),ha x,ha y]
      have h' : dist x y ≤ 2*K*|B i x-B i y| := by
        nlinarith only [dom, hi, budget, mul_le_mul_of_nonneg_left image (by linarith : 0 ≤ K)]
      exact h'.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    have hd := lt_of_not_ge hfar
    have hp : 0 < r x := by
      by_contra hn
      rw [le_antisymm (le_of_not_gt hn) (hr x), mul_zero] at hd
      exact (not_lt_of_ge dist_nonneg) hd
    obtain ⟨c, hc⟩ := cover x hp
    have hrc : 63*r x ≤ 64*r (p c) := by
      linarith only [slow x (p c), hc, le_abs_self (r x-r (p c))]
    by_cases hnear : dist x y ≤ 8*r x
    · have hxc : dist x (p c) ≤ R c := by dsimp [R]; linarith only [hrc,hc,hp]
      have hyc : dist y (p c) ≤ R c := by
        dsimp [R]
        linarith only [dist_triangle y x (p c), dist_comm y x, hnear,hc,hrc,hp]
      obtain ⟨l, hl⟩ := flocal c x y hxc hyc
      refine ⟨Sum.inr (Sum.inr (Sum.inr (col c,l))), ?_⟩
      change dist x y ≤ U*|H (col c) l x-H (col c) l y|
      rw [fixH _ _ c rfl x hxc, fixH _ _ c rfl y hyc]
      simp only [V, sub_sub_sub_cancel_right]
      exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    have away (e : T (col c)) : 4*r x ≤ dist y (p e.val) := by
      by_contra hn
      have heNear := lt_of_not_ge hn
      by_cases he : c = e.val
      · rw [← he] at heNear
        have ht := dist_triangle x (p c) y
        rw [dist_comm (p c) y] at ht
        linarith only [ht,hc,hnear,heNear,hp]
      have hre : r x/2 ≤ r (p e.val) := by
        linarith only [slow y (p e.val), le_abs_self (r y-r (p e.val)),heNear,hxy,hp]
      have hm : r x/2 ≤ min (r (p c)) (r (p e.val)) :=
        le_min (by linarith only [hrc,hp]) hre
      have Hsep := (mul_le_mul_of_nonneg_left hm
        (show 0 ≤ 2*(U+8) by linarith)).trans (sep c e.val he e.property.symm)
      nlinarith only [Hsep, dist_triangle (p c) x (p e.val), dist_comm (p c) x,
        dist_triangle x y (p e.val),hc,hd,heNear,hp]
    let t : T (col c) := ⟨c,rfl⟩
    have zero : D (col c) (p c) = 0 := zeroD _ t
    have top := hD (col c) x (p c)
    rw [zero, sub_zero] at top
    have bot := lowD (col c) y (4*r x) ⟨t⟩ (fun e => by simpa using away e)
    have gap : r x ≤ |D (col c) x-D (col c) y| := by
      linarith only [hc, top, le_abs_self (D (col c) x), bot,
        neg_abs_le (D (col c) x-D (col c) y), hp]
    exact ⟨Sum.inr (Sum.inr (Sum.inl (col c))), hd.le.trans (mul_le_mul_of_nonneg_left gap upos)⟩
  refine ⟨G, lip, fun x y => ?_⟩
  rcases le_total (r x) (r y) with h | h
  · exact ordered x y h
  · obtain ⟨i, hi⟩ := ordered y x h
    exact ⟨i, by simpa only [dist_comm y x, abs_sub_comm (G i y) (G i x)] using hi⟩

theorem step_from_net {X I J L : Type*} [PseudoMetricSpace X]
    (Z : Set X) (a : X → Z) (nearest : ∀ x (z : Z), dist x (a x : X) ≤ dist x (z : X))
    (K U : ℝ) (hK : 1 ≤ K) (hU : U = 1024*(K+1))
    (B : I → Z → ℝ) (blip : ∀ i x y, |B i x-B i y| ≤ dist x y)
    (base : ∀ x y, ∃ i, dist x y ≤ K*|B i x-B i y|)
    (nets : Nets X J (2*(U+8)))
    (charts : ∀ c : X, ∀ h : ℝ, 0 < h → (∀ z : Z, h ≤ dist c (z : X)) →
      BallChart L c h (K+1)) :
    Chart X (Ix I J L) U := by
  classical
  let h (x : X) := dist x (a x : X)
  let r (x : X) := h x / 128
  have hr (x : X) : 0 ≤ r x := div_nonneg dist_nonneg (by norm_num)
  have one (x y : X) : h x - h y ≤ dist x y := by
    dsimp [h]
    linarith only [nearest x (a y), dist_triangle x y (a y : X)]
  have slow (x y : X) : 128*|r x-r y| ≤ dist x y := by
    have H : |h x-h y| ≤ dist x y :=
      abs_le.mpr ⟨by linarith only [one y x, dist_comm y x], one x y⟩
    simp only [r, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 128)]
    linarith only [H]
  obtain ⟨C, pos, cover, col, sep⟩ := nets r hr slow
  have make (c : ↥C) := charts c.val (h c.val)
    (show 0 < h c.val by
      have H := pos c.val c.property
      dsimp only [r] at H
      linarith only [H]) (nearest c.val)
  have mk' (c : ↥C) : ∃ F : L → X → ℝ,
      (∀ l x y, dist x c.val < h c.val → dist y c.val < h c.val →
        |F l x - F l y| ≤ dist x y) ∧
      ∀ x y, dist x c.val < h c.val → dist y c.val < h c.val →
        ∃ l, dist x y ≤ (K+1)*|F l x - F l y| := make c
  choose F flip' fdet using mk'
  have core (c : ↥C) (x : X) (hx : dist x c.val ≤ 16*r c.val) : dist x c.val < h c.val := by
    have H := pos c.val c.property
    dsimp only [r] at H hx
    linarith only [H,hx]
  have extendB (i : I) := envelope (fun z : Z => (z : X)) (B i) (blip i)
  choose E eLip eFix _ using extendB
  refine whitney_with_centers K hK U hU r hr slow (fun x => (a x : X))
    (fun x => by dsimp [r,h]; linarith) E eLip ?_
    (fun c : ↥C => c.val) (fun c => col c.val) ?_ ?_ F ?_ ?_
  · intro x y
    obtain ⟨i, hi⟩ := base (a x) (a y)
    refine ⟨i, ?_⟩
    change dist (a x : X) (a y : X) ≤ K * |B i (a x) - B i (a y)| at hi
    simpa only [eFix] using hi
  · intro x hx
    obtain ⟨c,hc,hd⟩ := cover x hx
    exact ⟨⟨c,hc⟩,hd⟩
  · intro c e hne hcol
    exact sep c.val c.property e.val e.property (fun he => hne (Subtype.ext he)) hcol
  · intro c l x y hx hy
    exact flip' c l x y (core c x hx) (core c y hy)
  · intro c x y hx hy
    exact fdet c x y (core c x hx) (core c y hy)

-- This endpoint matches the Whitney interface used by the rank induction.
theorem gluePart :
    ∀ {X I J L : Type} [PseudoMetricSpace X] (Z : Set X) (a : X → Z),
      (∀ x (z : Z), dist x (a x : X) ≤ dist x (z : X)) →
      ∀ K U : ℝ, 1 ≤ K → U = 1024*(K+1) →
      ∀ B : I → Z → ℝ, (∀ i x y, |B i x-B i y| ≤ dist x y) →
      (∀ x y, ∃ i, dist x y ≤ K*|B i x-B i y|) →
      Nets X J (2*(U+8)) →
      (∀ c h, 0 < h → (∀ z : Z, h ≤ dist c (z : X)) → BallChart L c h (K+1)) →
      Chart X (Ix I J L) U := by
  intro X I J L _ Z a ha K U hK hU B hl hd hn hc
  exact step_from_net Z a ha K U hK hU B hl hd hn hc

end
end BoxFaceStep
```
