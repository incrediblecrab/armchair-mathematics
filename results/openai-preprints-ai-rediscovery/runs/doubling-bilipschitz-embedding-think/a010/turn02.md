```lean
theorem lipschitz_height_annulus_detector
    {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (A : Finset S) (h : S → ℝ)
    (hlip : ∀ u v : S, h u - h v ≤ dist u v)
    (K : ℝ) (hK : 1 ≤ K) (n : ℕ) (hn : 8192 * K^2 < (2 : ℝ)^n) :
    ∃ G : Fin (b^n + 1) → S → ℝ,
      (∀ i x y, G i x - G i y ≤ dist x y) ∧
      ∀ x ∈ A, ∀ y : S, 0 < h x → h x ≤ dist x y → dist x y ≤ K * h x →
        ∃ i, h x / 16 ≤ G i x - G i y := by
  classical
  have net (B : Finset S) :
      ∃ C : Finset S, (∀ c ∈ C, 0 < h c) ∧
        (∀ u ∈ C, ∀ v ∈ C, u ≠ v → h u ≤ 64 * dist u v) ∧
        ∀ x ∈ B, 0 < h x → ∃ c ∈ C, 32 * dist x c ≤ h x := by
    induction B using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp, by simp⟩
    | insert x B hx ih =>
      obtain ⟨C, hp, hs, hc⟩ := ih
      by_cases H : 0 < h x → ∃ c ∈ C, 32 * dist x c ≤ h x
      · refine ⟨C, hp, hs, ?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with he | hu
        · subst u
          exact H
        · exact hc u hu
      · have px : 0 < h x := by
          by_contra hh
          exact H (fun hh' => (hh hh').elim)
        have far (c : S) (hc' : c ∈ C) : h x < 32 * dist x c :=
          lt_of_not_ge (fun bad => H (fun _ => ⟨c, hc', bad⟩))
        refine ⟨insert x C, ?_, ?_, ?_⟩
        · intro c hmem
          rcases Finset.mem_insert.mp hmem with he | hmem
          · simpa only [he] using px
          · exact hp c hmem
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with he | hu
          · subst u
            have hv' := (Finset.mem_insert.mp hv).resolve_left huv.symm
            linarith only [far v hv', (show 0 ≤ dist x v from dist_nonneg)]
          · rcases Finset.mem_insert.mp hv with he | hv
            · subst v
              have H' := hlip u x
              rw [dist_comm u x] at H' ⊢
              linarith only [H', far u hu, (show 0 ≤ dist x u from dist_nonneg)]
            · exact hs u hu v hv huv
        · intro u hu pu
          rcases Finset.mem_insert.mp hu with he | hu
          · subst u
            exact ⟨x, Finset.mem_insert_self .., by simpa using px.le⟩
          · obtain ⟨c, hc', hd⟩ := hc u hu pu
            exact ⟨c, Finset.mem_insert_of_mem hc', hd⟩
  obtain ⟨C, posC, sepC, cover⟩ := net A
  let R : ℝ := 8*K
  have hK0 : 0 < K := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hN : 128*R^2 < (2 : ℝ)^n := by dsimp [R]; nlinarith only [hn]
  let near (u v : S) : Prop :=
    h u ≤ R*h v ∧ h v ≤ R*h u ∧ dist u v ≤ R*h u ∧ dist u v ≤ R*h v
  have symNear (u v : S) (H : near u v) : near v u :=
    ⟨H.2.1, H.1, (dist_comm v u).le.trans H.2.2.2,
      (dist_comm v u).le.trans H.2.2.1⟩
  have cap (c : S) (hc : c ∈ C) : (C.filter (near c)).card ≤ b^n := by
    let r : ℝ := h c / (128*R)
    have hr : 0 < r := div_pos (posC c hc) (by positivity)
    have E : (128*R)*r = h c := by
      dsimp only [r]
      field_simp [ne_of_gt hR] <;> ring
    apply prism_pack_labels hb (fun z : S => z) r hr n c
    · intro u hu
      have H : near c u := (Finset.mem_filter.mp hu).2
      calc
        dist u c = dist c u := dist_comm ..
        _ ≤ R*h c := H.2.2.1
        _ = (128*R^2)*r := by rw [← E]; ring
        _ < _ := mul_lt_mul_of_pos_right hN hr
    · intro u hu v hv huv
      obtain ⟨huC, Hu⟩ := Finset.mem_filter.mp hu
      have Huc : h c ≤ R*h u := Hu.1
      have T := mul_le_mul_of_nonneg_left
        (sepC u huC v (Finset.mem_filter.mp hv).1 huv) hR.le
      change 2*r ≤ dist u v
      by_contra! bad
      have M := mul_lt_mul_of_pos_left bad (show 0 < 64*R by positivity)
      nlinarith only [M, T, E, Huc]
  have paint (B : Finset S) (hB : B ⊆ C) :
      ∃ t : S → Fin (b^n+1),
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → near u v → t u ≠ t v := by
    induction B using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert c B hc ih =>
      have hBC : B ⊆ C := fun _ hz => hB (Finset.mem_insert_of_mem hz)
      obtain ⟨t, ht⟩ := ih hBC
      let used := (B.filter (near c)).image t
      have hcard : used.card ≤ b^n := calc
        used.card ≤ (B.filter (near c)).card := Finset.card_image_le
        _ ≤ (C.filter (near c)).card := by
          apply Finset.card_le_card
          intro z hz
          obtain ⟨hzB, H⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hBC hzB, H⟩
        _ ≤ _ := cap c (hB (Finset.mem_insert_self ..))
      obtain ⟨j, hj⟩ : ∃ j : Fin (b^n+1), j ∉ used := by
        by_contra! H
        have U : Finset.univ ⊆ used := fun z _ => H z
        have T := Finset.card_le_card U
        simp only [Finset.card_univ, Fintype.card_fin] at T
        omega
      have avoid (v : S) (hv : v ∈ B) (H : near c v) : j ≠ t v := by
        intro he
        exact hj (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, H⟩, he.symm⟩)
      refine ⟨fun u => if u = c then j else t u, ?_⟩
      intro u hu v hv huv H
      by_cases huc : u = c
      · subst u
        have hvc : v ≠ c := huv.symm
        simpa [hvc] using avoid v ((Finset.mem_insert.mp hv).resolve_left hvc) H
      · have huB := (Finset.mem_insert.mp hu).resolve_left huc
        by_cases hvc : v = c
        · subst v
          simpa [huc] using (avoid u huB (symNear u c H)).symm
        · simpa [huc, hvc] using ht u huB v ((Finset.mem_insert.mp hv).resolve_left hvc) huv H
  obtain ⟨t, ht⟩ := paint C (fun _ hz => hz)
  have envelope (B : Finset S) : ∃ f : S → ℝ,
      (∀ x y, f x - f y ≤ dist x y) ∧
      (∀ c ∈ B, ∀ x, h c/4 - dist x c ≤ f x) ∧
      ∀ x, f x = 0 ∨ ∃ c ∈ B, f x = h c/4 - dist x c := by
    induction B using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, fun x y => by simpa using (dist_nonneg : 0 ≤ dist x y),
        by simp, fun _ => Or.inl rfl⟩
    | insert c B hc ih =>
      obtain ⟨f, hf, hdom, hhit⟩ := ih
      refine ⟨fun x => max (h c/4 - dist x c) (f x), ?_, ?_, ?_⟩
      · intro x y
        apply sub_le_iff_le_add.mpr
        apply max_le
        · have T := dist_triangle y x c
          rw [dist_comm y x] at T
          linarith only [T, le_max_left (h c/4 - dist y c) (f y)]
        · linarith only [hf x y, le_max_right (h c/4 - dist y c) (f y)]
      · intro z hz x
        rcases Finset.mem_insert.mp hz with he | hz
        · subst z
          exact le_max_left ..
        · exact (hdom z hz x).trans (le_max_right ..)
      · intro x
        by_cases H : h c/4 - dist x c ≤ f x
        · rcases hhit x with hz | ⟨z, hz, he⟩
          · exact Or.inl ((max_eq_right H).trans hz)
          · exact Or.inr ⟨z, Finset.mem_insert_of_mem hz, (max_eq_right H).trans he⟩
        · exact Or.inr ⟨c, Finset.mem_insert_self .., max_eq_left (le_of_not_ge H)⟩
  choose G hG hdom hhit using
    fun i : Fin (b^n+1) => envelope (C.filter (fun z => t z = i))
  refine ⟨G, hG, ?_⟩
  intro x hx y px lo hi
  obtain ⟨c, hc, hxc⟩ := cover x hx px
  refine ⟨t c, ?_⟩
  have low := hdom (t c) c (Finset.mem_filter.mpr ⟨hc, rfl⟩) x
  have cL := hlip x c
  have cU := hlip c x
  rw [dist_comm c x] at cU
  have upper : G (t c) y ≤ h x/8 := by
    rcases hhit (t c) y with zero | ⟨z, hz, he⟩
    · linarith
    · obtain ⟨hzC, hcolor⟩ := Finset.mem_filter.mp hz
      by_contra! big
      have cone : h x/8 < h z/4 - dist y z := by linarith only [he, big]
      have hcz : c ≠ z := by
        intro eq
        subst z
        have T := dist_triangle x c y
        rw [dist_comm c y] at T
        linarith only [cone, hxc, cU, lo, px, T]
      have zU := hlip z x
      have T := dist_triangle z y x
      rw [dist_comm z y, dist_comm y x] at T
      have U := dist_triangle c x z
      rw [dist_comm c x, dist_comm x z] at U
      have X : h x ≤ K*h x := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hK px.le
      have Z : h x/2 ≤ h z := by
        linarith only [cone, (show 0 ≤ dist y z from dist_nonneg)]
      have V : h x/2 ≤ h c := by linarith only [cL, hxc, px]
      have ZK := mul_le_mul_of_nonneg_left Z hK0.le
      have VK := mul_le_mul_of_nonneg_left V hK0.le
      have guard : near c z := by
        dsimp only [near, R]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          nlinarith only [cone, hxc, cU, hi, px, zU, T, U, X, ZK, VK]
      exact ht c hc z hzC hcz guard hcolor.symm
  linarith only [low, upper, cL, hxc, px]
```
