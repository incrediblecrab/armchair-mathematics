```lean
namespace DetourScaleBarrier

private theorem makeNet {X : Type*} [PseudoMetricSpace X] (r : ℝ) (hr : 0 < r)
    (s : Finset X) :
    ∃ C : Finset X, (∀ x ∈ s, ∃ z ∈ C, dist x z < r) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → r ≤ dist x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨C, hc, hs⟩ := ih
    by_cases h : ∃ z ∈ C, dist a z < r
    · refine ⟨C, ?_, hs⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h
      · exact hc _ hx'
    · have far (z : X) (hz : z ∈ C) : r ≤ dist a z :=
        le_of_not_gt (fun hd => h ⟨z, hz, hd⟩)
      refine ⟨insert a C, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨_, Finset.mem_insert_self .., by simpa using hr⟩
        · obtain ⟨z, hz, hd⟩ := hc _ hx'
          exact ⟨z, Finset.mem_insert_of_mem hz, hd⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact (hxy rfl).elim
          · exact far _ hy'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · rw [dist_comm]
            exact far _ hx'
          · exact hs _ hx' _ hy' hxy

private theorem paint {X : Type*} [PseudoMetricSpace X] (N : ℕ) (t : ℝ)
    (C : Finset X) (cap : ∀ z : X, ∀ T : Finset X, T ⊆ C →
      (∀ y ∈ T, dist y z < t) → T.card ≤ N) :
    ∃ f : X → Fin (N+1), ∀ u ∈ C, ∀ v ∈ C,
      dist u v < t → f u = f v → u = v := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, Nat.zero_lt_succ _⟩, by simp⟩
  | @insert x C _ ih =>
    obtain ⟨f, hf⟩ := ih (fun z T ht hb =>
      cap z T (fun _ hy => Finset.mem_insert_of_mem (ht hy)) hb)
    let T := C.filter (fun y => dist y x < t)
    have hTC : T ⊆ C := Finset.filter_subset _ _
    have hT : T.card ≤ N := cap x T
      (fun _ hy => Finset.mem_insert_of_mem (hTC hy))
      (fun y hy => (Finset.mem_filter.mp hy).2)
    have hc : (T.image f).card ≤ N := Finset.card_image_le.trans hT
    obtain ⟨j, hj⟩ : ∃ j : Fin (N+1), j ∉ T.image f := by
      by_contra! h
      have H := Finset.card_le_card
        (show (Finset.univ : Finset (Fin (N+1))) ⊆ T.image f from fun z _ => h z)
      simp only [Finset.card_univ, Fintype.card_fin] at H
      omega
    have neq (y : X) (hy : y ∈ C) (hd : dist y x < t) : f y ≠ j := by
      intro E
      apply hj
      rw [← E]
      exact Finset.mem_image_of_mem f (show y ∈ T from Finset.mem_filter.mpr ⟨hy, hd⟩)
    refine ⟨fun y => if y = x then j else f y, ?_⟩
    intro u hu v hv hd he
    by_cases U : u = x
    · subst u
      by_cases V : v = x
      · exact V.symm
      · have hv' := (Finset.mem_insert.mp hv).resolve_left V
        have E : j = f v := by simpa [V] using he
        exact (neq v hv' (by rwa [dist_comm v x]) E.symm).elim
    · have hu' := (Finset.mem_insert.mp hu).resolve_left U
      by_cases V : v = x
      · subst v
        have E : f u = j := by simpa [U] using he
        exact (neq u hu' hd E).elim
      · exact hf u hu' v ((Finset.mem_insert.mp hv).resolve_left V) hd
          (by simpa [U, V] using he)

private theorem tents {X : Type*} [PseudoMetricSpace X] (a : ℝ) (ha : 0 ≤ a)
    (C : Finset X) :
    ∃ g : X → ℝ, (∀ x y, g x - g y ≤ dist x y) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ a) ∧
      (∀ z ∈ C, ∀ x, a - dist x z ≤ g x) ∧
      (∀ x, (∀ z ∈ C, a ≤ dist x z) → g x = 0) := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun x y => by simpa using (dist_nonneg : 0 ≤ dist x y),
      fun _ => ⟨le_rfl, ha⟩, by simp, by simp⟩
  | @insert c C _ ih =>
    obtain ⟨g, hg, hb, hlo, hz⟩ := ih
    refine ⟨fun x => max (a - dist x c) (g x), ?_, ?_, ?_, ?_⟩
    · intro x y
      apply sub_le_iff_le_add.mpr
      apply max_le
      · have T := dist_triangle y x c
        rw [dist_comm y x] at T
        linarith only [T, le_max_left (a - dist y c) (g y)]
      · linarith only [hg x y, le_max_right (a - dist y c) (g y)]
    · intro x
      exact ⟨(hb x).1.trans (le_max_right ..),
        max_le (sub_le_self _ dist_nonneg) (hb x).2⟩
    · intro z h x
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact le_max_left ..
      · exact (hlo z h' x).trans (le_max_right ..)
    · intro x H
      change max (a - dist x c) (g x) = 0
      rw [hz x (fun z h => H z (Finset.mem_insert_of_mem h))]
      exact max_eq_right (sub_nonpos.mpr (H c (Finset.mem_insert_self ..)))

private theorem oneScale (S : Set RealL2) [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (r : ℝ) (hr : 0 < r) :
    ∃ tag : S → Fin (b^6+1), ∃ g : Fin (b^6+1) → S → ℝ,
      (∀ i x y, g i x - g i y ≤ dist x y) ∧
      (∀ i x, 0 ≤ g i x ∧ g i x ≤ r/2) ∧
      ∀ x y, r ≤ dist x y → dist x y ≤ 2*r →
        3*r/8 ≤ g (tag y) y - g (tag y) x := by
  classical
  obtain ⟨C, hc, hs⟩ := makeNet (X := S) (r/8) (by positivity) Finset.univ
  obtain ⟨lab, hlab⟩ := paint (b^6) (4*r) C (by
    intro z T hsub hball
    apply prism_pack_labels hb (fun u : S => u) (r/16) (by positivity) 6 z T
    · intro i hi
      linarith only [hball i hi]
    · intro i hi j hj hij
      linarith only [hs i (hsub hi) j (hsub hj) hij])
  choose rep hmem hdist using fun y : S => hc y (Finset.mem_univ y)
  let Cc (i : Fin (b^6+1)) := C.filter (fun z => lab z = i)
  choose g hLip hbound hlo hzero using fun i : Fin (b^6+1) =>
    tents (r/2) (by positivity) (Cc i)
  refine ⟨fun y => lab (rep y), g, hLip, hbound, ?_⟩
  intro x y hlow hupp
  have hx : g (lab (rep y)) x = 0 := by
    apply hzero
    intro z hz
    have hz' : z ∈ C ∧ lab z = lab (rep y) := Finset.mem_filter.mp hz
    by_contra! hclose
    have dz : dist z (rep y) < 4*r := by
      have T := dist_triangle z x (rep y)
      rw [dist_comm z x] at T
      linarith only [T, dist_triangle x y (rep y), hdist y, hclose, hupp, hr]
    have zeq := hlab z hz'.1 (rep y) (hmem y) dz hz'.2
    rw [zeq] at hclose
    have T := dist_triangle x (rep y) y
    rw [dist_comm (rep y) y] at T
    linarith only [T, hdist y, hclose, hlow, hr]
  have hm : rep y ∈ Cc (lab (rep y)) := Finset.mem_filter.mpr ⟨hmem y, rfl⟩
  have H := hlo (lab (rep y)) (rep y) hm y
  rw [hx, sub_zero]
  linarith only [H, hdist y]

theorem hereditary_scale_potential (S : Set RealL2) [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) {J : Type*} (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ tag : J → S → Fin (b^6+1), ∀ (l : List J),
      l.Pairwise (fun j k => 128*r k ≤ r j) → ∀ c : Fin (b^6+1),
      ∃ F : S → ℝ, (∀ x y, F x - F y ≤ (32 : ℝ)^l.length * dist x y) ∧
        ∀ j ∈ l, ∀ x y, tag j y = c → r j ≤ dist x y → dist x y ≤ 2*r j →
          dist x y ≤ F y - F x := by
  classical
  choose tag g hLip hbnd hgain using fun j => oneScale S hb (r j) (hr j)
  refine ⟨tag, ?_⟩
  intro l hp c
  have wone (m : ℕ) : (1 : ℝ) ≤ 32^m := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; linarith only [ih]
  have aux (L : List J) (pL : L.Pairwise (fun j k => 128*r k ≤ r j)) :
      ∃ F : S → ℝ, (∀ x y, F x - F y ≤ (32 : ℝ)^L.length * dist x y) ∧
        (∀ H : ℝ, 0 ≤ H → (∀ j ∈ L, r j ≤ H) →
          ∀ x, 0 ≤ F x ∧ F x ≤ 8*H) ∧
        ∀ j ∈ L, ∀ x y, tag j y = c → r j ≤ dist x y → dist x y ≤ 2*r j →
          dist x y ≤ F y - F x := by
    induction L with
    | nil =>
      refine ⟨fun _ => 0, ?_, ?_, by simp⟩
      · intro x y
        simpa using (dist_nonneg : 0 ≤ dist x y)
      · intro H hH _ _
        exact ⟨le_rfl, by positivity⟩
    | cons j L ih =>
      obtain ⟨hfar, hpair⟩ := List.pairwise_cons.mp pL
      obtain ⟨F, Lip, B, G⟩ := ih hpair
      have hj := hr j
      have sB (x : S) : 0 ≤ F x ∧ F x ≤ 8*(r j/128) :=
        B _ (by positivity) (fun k hk => by linarith only [hfar k hk]) x
      refine ⟨fun x => 8*g j c x + 9*F x, ?_, ?_, ?_⟩
      · intro x y
        simp only [List.length_cons, pow_succ]
        have hd : 0 ≤ dist x y := dist_nonneg
        have K := mul_le_mul_of_nonneg_right (wone L.length) hd
        linarith only [K, hd, hLip j c x y, Lip x y]
      · intro H _ hall x
        have hH := hall j (List.mem_cons_self ..)
        obtain ⟨A, B'⟩ := sB x
        obtain ⟨U, V⟩ := hbnd j c x
        constructor <;> linarith only [A, B', U, V, hH, hj]
      · intro k hk x y htag hlow hupp
        rcases List.mem_cons.mp hk with E | hk'
        · subst k
          have H := hgain j x y hlow hupp
          rw [htag] at H
          linarith only [H, (sB y).1, (sB x).2, hupp, hj]
        · have H := G k hk' x y htag hlow hupp
          linarith only [H, hLip j c x y]
  obtain ⟨F, Lip, _, G⟩ := aux l hp
  exact ⟨F, Lip, G⟩

/-- Arcs outside the selected scales and color can be charged at their own
lengths. Thus a detour violating the bound must have substantial omitted
length, not just one arc at a new scale. -/
theorem trimmed_lacunary_permutation_detour_barrier (S : Set RealL2) [Fintype S]
    {b : ℕ} (hb : DoublingAtMost S b) {J : Type*}
    (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ tag : J → S → Fin (b^6+1), ∀ (l : List J),
      l.Pairwise (fun j k => 128*r k ≤ r j) → ∀ (c : Fin (b^6+1))
        (n : ℕ) (s : Fin n → J) (x y : Fin n → S) (π : Equiv.Perm (Fin n))
        (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
        (∀ i, (s i ∈ l ∧ tag (s i) (y i) = c ∧
          r (s i) ≤ dist (x i) (y i) ∧ dist (x i) (y i) ≤ 2*r (s i)) ∨
          dist (x i) (y i) ≤ w i) →
        (∑ i, dist (x i) (y i)) ≤
          (32 : ℝ)^l.length * (∑ i, dist (y i) (x (π i))) +
          (1 + (32 : ℝ)^l.length) * ∑ i, w i := by
  obtain ⟨tag, ht⟩ := hereditary_scale_potential S hb r hr
  refine ⟨tag, ?_⟩
  intro l hp c n s x y π w hw h
  obtain ⟨F, Lip, gain⟩ := ht l hp c
  let K : ℝ := 32^l.length
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have step (i : Fin n) :
      dist (x i) (y i) ≤ F (y i) - F (x i) + (1+K)*w i := by
    rcases h i with ⟨hi, hc, hl, hu⟩ | he
    · have G := gain (s i) hi (x i) (y i) hc hl hu
      have W := mul_nonneg (show 0 ≤ 1+K by linarith only [hK]) (hw i)
      linarith only [G, W]
    · have H := Lip (x i) (y i)
      change F (x i) - F (y i) ≤ K * dist (x i) (y i) at H
      have E := mul_le_mul_of_nonneg_left he hK
      linarith only [H, E, he]
  have perm : (∑ i, F (x (π i))) = ∑ i, F (x i) := by
    first
    | exact Equiv.sum_comp π (fun i => F (x i))
    | exact Fintype.sum_equiv π (fun i => F (x (π i))) (fun i => F (x i))
        (fun _ => rfl)
  calc
    (∑ i, dist (x i) (y i)) ≤ ∑ i, (F (y i) - F (x i) + (1+K)*w i) :=
      Finset.sum_le_sum (fun i _ => step i)
    _ = (∑ i, (F (y i) - F (x (π i)))) + (1+K)*(∑ i, w i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, perm]
    _ ≤ (∑ i, K * dist (y i) (x (π i))) + (1+K)*(∑ i, w i) :=
      add_le_add (Finset.sum_le_sum (fun i _ => Lip (y i) (x (π i)))) le_rfl
    _ = _ := by simp only [← Finset.mul_sum, K]

theorem lacunary_permutation_detour_barrier (S : Set RealL2) [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) {J : Type*} (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ tag : J → S → Fin (b^6+1), ∀ (l : List J),
      l.Pairwise (fun j k => 128*r k ≤ r j) → ∀ (c : Fin (b^6+1))
        (n : ℕ) (s : Fin n → J) (x y : Fin n → S) (π : Equiv.Perm (Fin n)),
        (∀ i, s i ∈ l ∧ tag (s i) (y i) = c ∧
          r (s i) ≤ dist (x i) (y i) ∧ dist (x i) (y i) ≤ 2*r (s i)) →
        (∑ i, dist (x i) (y i)) ≤ (32 : ℝ)^l.length * ∑ i, dist (y i) (x (π i)) := by
  obtain ⟨tag, ht⟩ := trimmed_lacunary_permutation_detour_barrier S hb r hr
  refine ⟨tag, ?_⟩
  intro l hp c n s x y π h
  simpa using ht l hp c n s x y π (fun _ => 0) (fun _ => le_rfl)
    (fun i => Or.inl (h i))

end DetourScaleBarrier
```
