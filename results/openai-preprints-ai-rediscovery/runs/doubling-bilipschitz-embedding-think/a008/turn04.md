```lean
section
set_option maxHeartbeats 6000000

private theorem wb_net {X : Type*} [PseudoMetricSpace X] (H : X → ℝ)
    (A : Finset X) (hp : ∀ x ∈ A, 0 < H x) :
    ∃ N : Finset X, N ⊆ A ∧
      (∀ u ∈ N, ∀ v ∈ N, u ≠ v → H u + H v ≤ 512 * dist u v) ∧
      ∀ x ∈ A, ∃ u ∈ N, 512 * dist x u < H x + H u := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, fun _ hx => hx, by simp, by simp⟩
  | @insert z A hz ih =>
    obtain ⟨N, sub, sep, cov⟩ := ih (fun x hx => hp x (Finset.mem_insert_of_mem hx))
    by_cases hit : ∃ u ∈ N, 512 * dist z u < H z + H u
    · refine ⟨N, fun _ hu => Finset.mem_insert_of_mem (sub hu), sep, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hit
      · exact cov x hx
    · have far (v : X) (hv : v ∈ N) : H z + H v ≤ 512 * dist z v :=
        le_of_not_gt (fun e => hit ⟨v, hv, e⟩)
      refine ⟨insert z N, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (sub hu)
      · intro u hu v hv huv
        by_cases eu : u = z
        · subst u
          exact far v ((Finset.mem_insert.mp hv).resolve_left huv.symm)
        by_cases ev : v = z
        · subst v
          simpa only [add_comm (H z) (H u), dist_comm z u] using
            far u ((Finset.mem_insert.mp hu).resolve_left eu)
        exact sep u ((Finset.mem_insert.mp hu).resolve_left eu)
          v ((Finset.mem_insert.mp hv).resolve_left ev) huv
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · refine ⟨_, Finset.mem_insert_self .., ?_⟩
          rw [dist_self, mul_zero]
          linarith only [hp z (Finset.mem_insert_self ..)]
        · obtain ⟨u, hu, he⟩ := cov x hx
          exact ⟨u, Finset.mem_insert_of_mem hu, he⟩

private theorem wb_paint {X : Type*} (N : Finset X) (K : ℕ) (E : X → X → Prop)
    (sym : ∀ u v, E u v → E v u)
    (cap : ∀ z ∈ N, ∀ C : Finset X, C ⊆ N → (∀ u ∈ C, E u z) → C.card ≤ K) :
    ∃ col : X → Fin (K+1),
      ∀ u ∈ N, ∀ v ∈ N, u ≠ v → col u = col v → ¬ E u v := by
  classical
  have aux (A : Finset X) (hA : A ⊆ N) :
      ∃ col : X → Fin (K+1),
        ∀ u ∈ A, ∀ v ∈ A, u ≠ v → col u = col v → ¬ E u v := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert z A hz ih =>
      have sub : A ⊆ N := fun _ hu => hA (Finset.mem_insert_of_mem hu)
      obtain ⟨col, hcol⟩ := ih sub
      let B := A.filter (fun u => E u z)
      let U := B.image col
      have count : U.card ≤ K := Finset.card_image_le.trans
        (cap z (hA (Finset.mem_insert_self ..)) B
          (fun _ hu => sub (Finset.mem_filter.mp hu).1)
          (fun _ hu => (Finset.mem_filter.mp hu).2))
      obtain ⟨k, hk⟩ : ∃ k : Fin (K+1), k ∉ U := by
        by_contra! all
        have J := Finset.card_le_card
          (show (Finset.univ : Finset (Fin (K+1))) ⊆ U from fun u _ => all u)
        simp only [Finset.card_univ, Fintype.card_fin] at J
        omega
      have ban (v : X) (hv : v ∈ A) (he : k = col v) : ¬ E v z := fun h =>
        hk (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩, he.symm⟩)
      refine ⟨fun u => if u = z then k else col u, ?_⟩
      intro u hu v hv huv he
      by_cases eu : u = z
      · subst u
        exact fun e => ban v ((Finset.mem_insert.mp hv).resolve_left huv.symm)
          (by simpa [huv.symm] using he) (sym _ _ e)
      by_cases ev : v = z
      · subst v
        exact ban u ((Finset.mem_insert.mp hu).resolve_left eu)
          (by simpa [eu] using he.symm)
      exact hcol u ((Finset.mem_insert.mp hu).resolve_left eu)
        v ((Finset.mem_insert.mp hv).resolve_left ev) huv (by simpa [eu, ev] using he)
  exact aux N (fun _ hu => hu)

private theorem wb_envelope {X : Type*} (A : Finset X) (g : X → X → ℝ) :
    ∃ G : X → ℝ, (∀ x, 0 ≤ G x) ∧
      (∀ u ∈ A, ∀ x, g u x ≤ G x) ∧
      ∀ x t, 0 ≤ t → (∀ u ∈ A, g u x ≤ t) → G x ≤ t := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => le_rfl, by simp, fun _ _ ht _ => ht⟩
  | @insert z A hz ih =>
    obtain ⟨G, G0, dom, least⟩ := ih
    refine ⟨fun x => max (g z x) (G x), fun x => (G0 x).trans (le_max_right ..), ?_, ?_⟩
    · intro u hu x
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact le_max_left ..
      · exact (dom u hu x).trans (le_max_right ..)
    · intro x t ht hh
      exact max_le (hh z (Finset.mem_insert_self ..))
        (least x t ht (fun u hu => hh u (Finset.mem_insert_of_mem hu)))

theorem whitney_ball_chart
    {S : Set RealL2} [Fintype S] {b : ℕ} (hb : DoublingAtMost S b)
    (t k : ℕ) (H : S → ℝ) (hH : ∀ x y, H x - H y ≤ dist x y)
    (g : S → Fin k → S → ℝ) (D : ℝ)
    (hlip : ∀ u j x y, dist x u < H u / 4 → dist y u < H u / 4 →
      g u j x - g u j y ≤ dist x y)
    (hlow : ∀ u x y, dist x u < H u / 16 → dist y u < H u / 16 →
      ∃ j, dist x y ≤ D * |g u j x - g u j y|) :
    ∃ F : Fin (b^(t+16)+1) → Option (Fin k) → S → ℝ,
      (∀ c j x y, |F c j x - F c j y| ≤ dist x y) ∧
      ∀ x y, 0 < H x → dist x y ≤ (2:ℝ)^t * H x →
        dist x y ≤ 2*(2:ℝ)^t * |H x - H y| ∨
        (∃ c, dist x y ≤ 8*(2:ℝ)^t * |F c none x - F c none y|) ∨
        ∃ c j, dist x y ≤ D * |F c (some j) x - F c (some j) y| := by
  classical
  let A : ℝ := 2^t
  have A1 : 1 ≤ A := calc
    (1:ℝ) = 2^0 := by norm_num
    _ ≤ (2:ℝ)^t := pow_le_pow_right₀ (by norm_num) (Nat.zero_le t)
  have hA : 0 < A := by linarith only [A1]
  let Pts := Finset.univ.filter (fun x : S => 0 < H x)
  obtain ⟨N, sub, sep, cov⟩ := wb_net H Pts (fun _ hx => (Finset.mem_filter.mp hx).2)
  have pos (z : S) (hz : z ∈ N) : 0 < H z := (Finset.mem_filter.mp (sub hz)).2
  let E (u v : S) := H u ≤ 4*H v ∧ H v ≤ 4*H u ∧ dist u v < 4*A*(H u+H v)
  have sym (u v : S) (e : E u v) : E v u := by
    refine ⟨e.2.1, e.1, ?_⟩
    simpa only [dist_comm u v, add_comm (H u) (H v)] using e.2.2
  have cap (z : S) (hz : z ∈ N) (C : Finset S) (hC : C ⊆ N)
      (nb : ∀ u ∈ C, E u z) : C.card ≤ b^(t+16) := by
    have hz0 := pos z hz
    apply prism_pack_labels hb (fun u : S => u) (H z / 2048) (by positivity) (t+16) z C
    · intro u hu
      have e := nb u hu
      have J := mul_le_mul_of_nonneg_left
        (show H u + H z ≤ 5*H z by linarith only [e.1])
        (show 0 ≤ 4*A by positivity)
      have eqn : (2:ℝ)^(t+16)*(H z/2048) = 32*A*H z := by
        rw [pow_add]
        dsimp only [A]
        ring
      rw [eqn]
      nlinarith only [J, e.2.2, mul_pos hA hz0]
    · intro u hu v hv huv
      linarith only [(nb u hu).2.1, (nb v hv).2.1, sep u (hC hu) v (hC hv) huv]
  obtain ⟨col, hcol⟩ := wb_paint N (b^(t+16)) E sym cap
  let B (u q : S) := max 0 (H u / 4 - dist q u)
  let V (u : S) (j : Option (Fin k)) (q : S) : ℝ :=
    match j with
    | none => B u q
    | some l => min (B u q) (max 0 (H u/8 + (g u l q - g u l u)))
  have posV (u : S) (j : Option (Fin k)) (q : S) : 0 ≤ V u j q := by
    cases j with
    | none => exact le_max_left ..
    | some l => exact le_min (le_max_left ..) (le_max_left ..)
  have capV (u : S) (j : Option (Fin k)) (q : S) : V u j q ≤ B u q := by
    cases j with
    | none => exact le_rfl
    | some l => exact min_le_left ..
  have bdir (u x y : S) : B u x ≤ B u y + dist x y := by
    have gy : H u/4 - dist y u ≤ B u y := le_max_right ..
    have tri := dist_triangle y x u
    rw [dist_comm y x] at tri
    exact max_le (add_nonneg (le_max_left ..) dist_nonneg) (by linarith only [gy, tri])
  have vdir (u : S) (j : Option (Fin k)) (x y : S) : V u j x ≤ V u j y + dist x y := by
    have bt := bdir u x y
    by_cases ey : H u / 4 ≤ dist y u
    · have by0 : B u y = 0 := max_eq_left (by linarith only [ey])
      linarith only [capV u j x, bt, by0, posV u j y]
    by_cases ex : H u / 4 ≤ dist x u
    · have bx0 : B u x = 0 := max_eq_left (by linarith only [ex])
      linarith only [capV u j x, bx0, posV u j y, dist_nonneg (x := x) (y := y)]
    cases j with
    | none => exact bt
    | some l =>
      let T (q : S) := H u / 8 + (g u l q - g u l u)
      change min (B u x) (max 0 (T x)) ≤ min (B u y) (max 0 (T y)) + dist x y
      by_cases e : B u y ≤ max 0 (T y)
      · rw [min_eq_left e]
        exact (min_le_left ..).trans bt
      · rw [min_eq_right (le_of_not_ge e)]
        apply (min_le_right ..).trans
        apply max_le
        · exact add_nonneg (le_max_left ..) dist_nonneg
        · have J := hlip u l x y (lt_of_not_ge ex) (lt_of_not_ge ey)
          have TY : T y ≤ max 0 (T y) := le_max_right ..
          dsimp only [T] at TY ⊢
          linarith only [J, TY]
  have core (u : S) (l : Fin k) (q : S) (hu0 : 0 < H u) (hq : dist q u < H u/16) :
      V u (some l) q = H u/8 + (g u l q - g u l u) := by
    have hu : dist u u < H u/4 := by rw [dist_self]; linarith only [hu0]
    have hq' : dist q u < H u/4 := by linarith only [hu0, hq]
    have upper := hlip u l q u hq' hu
    have lower := hlip u l u q hu hq'
    rw [dist_comm u q] at lower
    have hp : 0 ≤ H u/8 + (g u l q - g u l u) := by linarith only [lower, hq, hu0]
    have hbnd : H u/8 + (g u l q - g u l u) ≤ B u q := by
      have J : H u/4 - dist q u ≤ B u q := le_max_right ..
      linarith only [upper, hq, J]
    change min (B u q) (max 0 _) = _
    rw [max_eq_right hp, min_eq_right hbnd]
  let Nc (c : Fin (b^(t+16)+1)) := N.filter (fun u => col u = c)
  have env (c : Fin (b^(t+16)+1)) (j : Option (Fin k)) :=
    wb_envelope (Nc c) (fun u q => V u j q)
  choose F F0 dom least using env
  have fdir (c : Fin (b^(t+16)+1)) (j : Option (Fin k)) (x y : S) :
      F c j x ≤ F c j y + dist x y := by
    apply least c j x _ (add_nonneg (F0 c j y) dist_nonneg)
    intro u hu
    linarith only [vdir u j x y, dom c j u hu y]
  refine ⟨F, ?_, ?_⟩
  · intro c j x y
    have J := fdir c j y x
    rw [dist_comm y x] at J
    exact abs_le.mpr ⟨by linarith only [J], by linarith only [fdir c j x y]⟩
  intro x y hx hxy
  change dist x y ≤ A * H x at hxy
  by_cases big : H x ≤ 2*|H x - H y|
  · apply Or.inl
    calc
      dist x y ≤ A*H x := hxy
      _ ≤ A*(2*|H x-H y|) := mul_le_mul_of_nonneg_left big hA.le
      _ = _ := by change A*(2*_) = 2*A*_; ring
  apply Or.inr
  have ylo : H x/2 ≤ H y := by linarith only [not_le.mp big, le_abs_self (H x-H y)]
  have yhi : H y ≤ 2*H x := by linarith only [not_le.mp big, neg_abs_le (H x-H y), hx]
  obtain ⟨u, hu, hd⟩ := cov x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hu0 := pos u hu
  have xu := hH x u
  have ux := hH u x
  rw [dist_comm u x] at ux
  have nearU : dist x u < H u/200 := by linarith only [hd, xu, hu0]
  have nearX : dist x u < H x/200 := by linarith only [hd, ux, hx]
  have isolated (q : S) (ql : H x/2 ≤ H q) (qu : H q ≤ 2*H x)
      (dq : dist x q ≤ A*H x) (j : Option (Fin k)) : F (col u) j q = V u j q := by
    apply le_antisymm _ (dom (col u) j u (Finset.mem_filter.mpr ⟨hu, rfl⟩) q)
    apply least (col u) j q _ (posV u j q)
    intro v hv
    by_cases ev : v = u
    · subst v; exact le_rfl
    have hvN : v ∈ N := (Finset.mem_filter.mp hv).1
    have he : col v = col u := (Finset.mem_filter.mp hv).2
    have hv0 := pos v hvN
    have far : H v/4 ≤ dist q v := by
      by_contra! hit
      apply hcol v hvN u hu ev he
      have qv := hH q v
      have vq := hH v q
      rw [dist_comm v q] at vq
      refine ⟨by linarith only [vq, hit, qu, xu, nearU, hu0],
        by linarith only [qv, hit, ql, ux, nearX, hx], ?_⟩
      have vqu := dist_triangle v q u
      rw [dist_comm v q] at vqu
      have qxu := dist_triangle q x u
      rw [dist_comm q x] at qxu
      have xuA := mul_le_mul_of_nonneg_left
        (show H x ≤ 2*H u by linarith only [xu, nearU, hu0]) hA.le
      nlinarith only [vqu, qxu, hit, nearU, dq, xuA, hv0, hu0,
        mul_le_mul_of_nonneg_right A1 hv0.le, mul_le_mul_of_nonneg_right A1 hu0.le]
    have eq0 : B v q = 0 := max_eq_left (by linarith only [far])
    exact (capV v j q).trans (by rw [eq0]; exact posV u j q)
  have xeq (j : Option (Fin k)) : F (col u) j x = V u j x :=
    isolated x (by linarith only [hx]) (by linarith only [hx])
      (by rw [dist_self]; exact (mul_pos hA hx).le) j
  have yeq (j : Option (Fin k)) : F (col u) j y = V u j y := isolated y ylo yhi hxy j
  by_cases close : dist x y ≤ H x/32
  · have dx : dist x u < H u/16 := by linarith only [nearU, hu0]
    have dy : dist y u < H u/16 := by
      have J := dist_triangle y x u
      rw [dist_comm y x] at J
      linarith only [J, close, nearU, xu, hu0]
    obtain ⟨j, hj⟩ := hlow u x y dx dy
    refine Or.inr ⟨col u, j, ?_⟩
    have ed : V u (some j) x - V u (some j) y = g u j x - g u j y := by
      rw [core u j x hu0 dx, core u j y hu0 dy]
      ring
    rwa [xeq, yeq, ed]
  · refine Or.inl ⟨col u, ?_⟩
    rw [xeq, yeq]
    change dist x y ≤ 8*A*|B u x - B u y|
    have bx : B u x = H u/4 - dist x u := max_eq_right (by linarith only [nearU, hu0])
    have gain := le_abs_self (B u x - B u y)
    by_cases ey : dist y u ≤ H u/4
    · have by' : B u y = H u/4 - dist y u := max_eq_right (by linarith only [ey])
      have J := dist_triangle x u y
      rw [dist_comm u y] at J
      have L : dist x y ≤ 2*|B u x - B u y| := by
        linarith only [J, nearX, not_le.mp close, gain, bx, by']
      exact L.trans (mul_le_mul_of_nonneg_right (by linarith only [A1]) (abs_nonneg _))
    · have by' : B u y = 0 := max_eq_left (by linarith only [not_le.mp ey])
      have L : H x ≤ 8*|B u x - B u y| := by
        linarith only [gain, bx, by', nearU, xu, hu0]
      calc
        dist x y ≤ A*H x := hxy
        _ ≤ A*(8*|B u x-B u y|) := mul_le_mul_of_nonneg_left L hA.le
        _ = _ := by ring

end
```
