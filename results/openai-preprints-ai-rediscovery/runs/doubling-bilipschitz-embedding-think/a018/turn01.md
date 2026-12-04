```lean
inductive EscapeSqWalk {X : Type*} [PseudoMetricSpace X] : X → X → ℝ → Prop where
  | stop (x : X) : EscapeSqWalk x x 0
  | step (x : X) {y z : X} {w : ℝ} (tail : EscapeSqWalk y z w) :
      EscapeSqWalk x z (dist x y ^ 2 + w)

/-- At one scale, a bounded number of quadratically smooth coordinates detect
every point from which escaping the scale costs substantial squared-step energy.
The same coordinate works against the entire indicated annulus. -/
theorem quadratic_escape_detectors {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (r : ℝ) (hr : 0 < r) :
    ∃ G : Fin (b ^ 5 + 1) → S → ℝ,
      (∀ i x, 0 ≤ G i x ∧ G i x ≤ r) ∧
      (∀ i x y, |G i x - G i y| ≤ dist x y ^ 2 / r) ∧
      ∀ x : S, ∃ i,
        (∀ y : S, 4*r ≤ dist x y → dist x y ≤ 8*r → G i y = 0) ∧
        ∀ E : ℝ, E ≤ r^2 →
          (∀ (z : S) (w : ℝ), r ≤ dist x z → EscapeSqWalk x z w → E ≤ w) →
          E / r ≤ G i x := by
  classical
  have net (A : Finset S) :
      ∃ T : Finset S,
        (∀ u ∈ T, ∀ v ∈ T, u ≠ v → r ≤ dist u v) ∧
        ∀ x ∈ A, ∃ z ∈ T, dist x z < r := by
    induction A using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp⟩
    | insert x A hx ih =>
      obtain ⟨T, hsep, hcov⟩ := ih
      by_cases h : ∃ z ∈ T, dist x z < r
      · refine ⟨T, hsep, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with he | hy
        · simpa only [he] using h
        · exact hcov y hy
      · have far (v : S) (hv : v ∈ T) : r ≤ dist x v :=
          le_of_not_gt (fun hnear => h ⟨v, hv, hnear⟩)
        refine ⟨insert x T, ?_, ?_⟩
        · intro u hu v hv huv
          by_cases hux : u = x
          · subst u
            exact far v ((Finset.mem_insert.mp hv).resolve_left (Ne.symm huv))
          · by_cases hvx : v = x
            · subst v
              rw [dist_comm]
              exact far u ((Finset.mem_insert.mp hu).resolve_left hux)
            · exact hsep u ((Finset.mem_insert.mp hu).resolve_left hux)
                v ((Finset.mem_insert.mp hv).resolve_left hvx) huv
        · intro y hy
          rcases Finset.mem_insert.mp hy with he | hy
          · subst y
            exact ⟨x, Finset.mem_insert_self _ _, by simpa using hr⟩
          · obtain ⟨z, hz, hzy⟩ := hcov y hy
            exact ⟨z, Finset.mem_insert_of_mem hz, hzy⟩
  obtain ⟨T, hsep, hcov⟩ := net Finset.univ
  choose p hmem hnear using fun x : S => hcov x (Finset.mem_univ x)
  have coloring (A : Finset S) : A ⊆ T →
      ∃ f : S → Fin (b^5+1), ∀ u ∈ A, ∀ v ∈ A,
        u ≠ v → dist u v < 16*r → f u ≠ f v := by
    induction A using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 0, by simp⟩
    | insert x A hx ih =>
      intro hsub
      have hsub' : A ⊆ T := fun _ hz => hsub (Finset.mem_insert_of_mem hz)
      obtain ⟨f, hf⟩ := ih hsub'
      let B := A.filter (fun z => dist z x < 16*r)
      have small : B.card ≤ b^5 := by
        apply prism_pack_labels hb (fun z : S => z) (r/2) (by linarith) 5 x B
        · intro z hz
          have h : dist z x < 16*r := (Finset.mem_filter.mp hz).2
          dsimp
          linarith
        · intro u hu v hv huv
          have h := hsep u (hsub' (Finset.mem_filter.mp hu).1)
            v (hsub' (Finset.mem_filter.mp hv).1) huv
          dsimp
          linarith
      have fresh : ∃ i : Fin (b^5+1), i ∉ B.image f := by
        by_contra hn
        have hall : Finset.univ ⊆ B.image f := by
          intro i _
          by_contra hi
          exact hn ⟨i, hi⟩
        have L := Finset.card_le_card hall
        rw [Finset.card_univ, Fintype.card_fin] at L
        have L' : (B.image f).card ≤ B.card := Finset.card_image_le
        omega
      obtain ⟨i, hi⟩ := fresh
      have avoid (v : S) (hv : v ∈ A) (hd : dist v x < 16*r) : i ≠ f v := by
        intro he
        apply hi
        rw [he]
        exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hv, hd⟩ : v ∈ B)
      refine ⟨fun u => if u = x then i else f u, ?_⟩
      intro u hu v hv huv hd
      by_cases hux : u = x
      · subst u
        simp only [if_pos rfl, if_neg (Ne.symm huv)]
        exact avoid v ((Finset.mem_insert.mp hv).resolve_left (Ne.symm huv))
          (by rwa [dist_comm])
      · by_cases hvx : v = x
        · subst v
          simp only [if_neg hux, if_pos rfl]
          exact Ne.symm (avoid u ((Finset.mem_insert.mp hu).resolve_left hux) hd)
        · simp only [if_neg hux, if_neg hvx]
          exact hf u ((Finset.mem_insert.mp hu).resolve_left hux)
            v ((Finset.mem_insert.mp hv).resolve_left hvx) huv hd
  obtain ⟨col, proper⟩ := coloring T (fun _ hz => hz)
  let U (i : Fin (b^5+1)) (z : S) : Prop :=
    ∃ c ∈ T, col c = i ∧ dist z c < 2*r
  let costs (i : Fin (b^5+1)) (x : S) : Set ℝ :=
    {w | w = r^2 ∨ ∃ z : S, ¬ U i z ∧ EscapeSqWalk x z w}
  let H (i : Fin (b^5+1)) (x : S) := sInf (costs i x)
  have walk_nonneg {x z : S} {w : ℝ} (hw : EscapeSqWalk x z w) : 0 ≤ w := by
    induction hw with
    | stop => exact le_rfl
    | step => exact add_nonneg (sq_nonneg _) (by assumption)
  have necost (i) (x : S) : (costs i x).Nonempty := ⟨r^2, Or.inl rfl⟩
  have base (i) (x : S) : ∀ w ∈ costs i x, 0 ≤ w := by
    rintro w (he | ⟨z, _, hw⟩)
    · rw [he]
      exact sq_nonneg _
    · exact walk_nonneg hw
  have bdd (i) (x : S) : BddBelow (costs i x) := ⟨0, base i x⟩
  have nonnegH (i) (x : S) : 0 ≤ H i x := le_csInf (necost i x) (base i x)
  have cap (i) (x : S) : H i x ≤ r^2 :=
    csInf_le (bdd i x) (show r^2 ∈ costs i x from Or.inl rfl)
  have slope (i) (x y : S) : H i x - dist x y ^ 2 ≤ H i y := by
    apply le_csInf (necost i y)
    rintro w (he | ⟨z, hz, hw⟩)
    · rw [he]
      linarith only [cap i x, sq_nonneg (dist x y)]
    · have h : dist x y ^ 2 + w ∈ costs i x :=
        Or.inr ⟨z, hz, EscapeSqWalk.step x hw⟩
      have h' : H i x ≤ dist x y ^ 2 + w := csInf_le (bdd i x) h
      linarith only [h']
  refine ⟨fun i x => H i x / r, ?_, ?_, ?_⟩
  · intro i x
    exact ⟨div_nonneg (nonnegH i x) hr.le,
      (div_le_iff₀ hr).mpr (by simpa only [pow_two] using cap i x)⟩
  · intro i x y
    change |H i x / r - H i y / r| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hr]
    have h₁ := slope i x y
    have h₂ := slope i y x
    rw [dist_comm y x] at h₂
    exact div_le_div_of_nonneg_right
      (abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩) hr.le
  · intro x
    refine ⟨col (p x), ?_, ?_⟩
    · intro y hl hu
      have hout : ¬ U (col (p x)) y := by
        rintro ⟨c, hc, he, hd⟩
        have h₁ := dist_triangle c y x
        rw [dist_comm c y, dist_comm y x] at h₁
        have h₂ := dist_triangle c x (p x)
        have hclose : dist c (p x) < 16*r := by
          linarith only [h₁, h₂, hd, hu, hnear x, hr]
        have heq : c = p x := by
          by_contra h
          exact proper c hc (p x) (hmem x) h hclose he
        rw [heq] at hd
        have h₃ := dist_triangle x (p x) y
        rw [dist_comm (p x) y] at h₃
        linarith only [h₃, hnear x, hd, hl, hr]
      have hzero : (0 : ℝ) ∈ costs (col (p x)) y :=
        Or.inr ⟨y, hout, EscapeSqWalk.stop y⟩
      have hz : H (col (p x)) y = 0 :=
        le_antisymm (csInf_le (bdd _ _) hzero) (nonnegH _ _)
      simp [hz]
    · intro E hE hexit
      apply div_le_div_of_nonneg_right _ hr.le
      apply le_csInf (necost _ _)
      rintro w (he | ⟨z, hz, hw⟩)
      · rwa [he]
      · apply hexit z w _ hw
        by_contra h
        have hlt : dist x z < r := lt_of_not_ge h
        apply hz
        refine ⟨p x, hmem x, rfl, (dist_triangle z x (p x)).trans_lt ?_⟩
        rw [dist_comm z x]
        linarith only [hlt, hnear x]
```
