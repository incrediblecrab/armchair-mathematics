```lean
theorem whitney_chart_upto_height
    {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (A : Finset S) (h : S → ℝ)
    (hlip : ∀ u v : S, h u - h v ≤ dist u v)
    (m : ℕ) (φ : S → Fin m → S → ℝ) (L : ℝ)
    (hφ : ∀ c i u v, dist u c ≤ h c / 8 → dist v c ≤ h c / 8 →
      φ c i u - φ c i v ≤ dist u v)
    (hchart : ∀ c u v, dist u c ≤ h c / 8 → dist v c ≤ h c / 8 →
      ∃ i, dist u v ≤ L * |φ c i u - φ c i v|)
    (K : ℝ) (hK : 1 ≤ K) (n : ℕ) (hn : 32768 * K^2 < (2 : ℝ)^n) :
    ∃ G : Fin (b^n + 1) → Option (Fin m) → S → ℝ,
      (∀ j i x y, G j i x - G j i y ≤ dist x y) ∧
      ∀ x ∈ A, ∀ y ∈ A, 0 < h x → dist x y ≤ K * h x →
        ∃ j i, dist x y ≤ max L (256*K) * |G j i x - G j i y| := by
  classical
  have net (B : Finset S) :
      ∃ C : Finset S, (∀ c ∈ C, 0 < h c) ∧
        (∀ u ∈ C, ∀ v ∈ C, u ≠ v → h u ≤ 256 * dist u v) ∧
        ∀ x ∈ B, 0 < h x → ∃ c ∈ C, 128 * dist x c ≤ h x := by
    induction B using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp, by simp⟩
    | insert x B hx ih =>
      obtain ⟨C, hp, hs, hc⟩ := ih
      by_cases H : 0 < h x → ∃ c ∈ C, 128 * dist x c ≤ h x
      · refine ⟨C, hp, hs, ?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with he | hu
        · subst u
          exact H
        · exact hc u hu
      · have px : 0 < h x := by
          by_contra hh
          exact H (fun hh' => (hh hh').elim)
        have far (c : S) (hc' : c ∈ C) : h x < 128 * dist x c :=
          lt_of_not_ge (fun bad => H (fun _ => ⟨c, hc', bad⟩))
        refine ⟨insert x C, ?_, ?_, ?_⟩
        · intro c hm
          rcases Finset.mem_insert.mp hm with he | hm
          · simpa only [he] using px
          · exact hp c hm
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with he | hu
          · subst u
            have hv' := (Finset.mem_insert.mp hv).resolve_left huv.symm
            linarith only [far v hv', (show 0 ≤ dist x v from dist_nonneg)]
          · rcases Finset.mem_insert.mp hv with he | hv
            · subst v
              have T := hlip u x
              rw [dist_comm u x] at T ⊢
              linarith only [T, far u hu, (show 0 ≤ dist x u from dist_nonneg)]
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
  have hN : 512*R^2 < (2 : ℝ)^n := by dsimp [R]; nlinarith only [hn]
  let near (u v : S) : Prop :=
    h u ≤ R*h v ∧ h v ≤ R*h u ∧ dist u v ≤ R*h u ∧ dist u v ≤ R*h v
  have symNear (u v : S) (H : near u v) : near v u :=
    ⟨H.2.1, H.1, (dist_comm v u).le.trans H.2.2.2,
      (dist_comm v u).le.trans H.2.2.1⟩
  have cap (c : S) (hc : c ∈ C) : (C.filter (near c)).card ≤ b^n := by
    let r : ℝ := h c / (512*R)
    have hr : 0 < r := div_pos (posC c hc) (by positivity)
    have E : (512*R)*r = h c := by
      dsimp only [r]
      field_simp [ne_of_gt hR]
    apply prism_pack_labels hb (fun z : S => z) r hr n c
    · intro u hu
      have H : near c u := (Finset.mem_filter.mp hu).2
      calc
        dist u c = dist c u := dist_comm ..
        _ ≤ R*h c := H.2.2.1
        _ = (512*R^2)*r := by rw [← E]; ring
        _ < _ := mul_lt_mul_of_pos_right hN hr
    · intro u hu v hv huv
      obtain ⟨huC, Hu⟩ := Finset.mem_filter.mp hu
      have Huc : h c ≤ R*h u := Hu.1
      have T := mul_le_mul_of_nonneg_left
        (sepC u huC v (Finset.mem_filter.mp hv).1 huv) hR.le
      change 2*r ≤ dist u v
      by_contra! bad
      have M := mul_lt_mul_of_pos_left bad (show 0 < 256*R by positivity)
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
  have envelope {I : Type} (p : I → S) (a : I → ℝ) (B : Finset I) :
      ∃ f : S → ℝ, (∀ x y, f x - f y ≤ dist x y) ∧
        (∀ z ∈ B, ∀ x, a z - dist x (p z) ≤ f x) ∧
        ∀ x, f x = 0 ∨ ∃ z ∈ B, f x = a z - dist x (p z) := by
    induction B using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, fun x y => by simp, by simp, fun _ => Or.inl rfl⟩
    | insert c B hc ih =>
      obtain ⟨f, hf, hd, he⟩ := ih
      refine ⟨fun x => max (a c - dist x (p c)) (f x), ?_, ?_, ?_⟩
      · intro x y
        apply sub_le_iff_le_add.mpr
        apply max_le
        · have T := dist_triangle y x (p c)
          rw [dist_comm y x] at T
          linarith only [T, le_max_left (a c - dist y (p c)) (f y)]
        · linarith only [hf x y, le_max_right (a c - dist y (p c)) (f y)]
      · intro z hz x
        rcases Finset.mem_insert.mp hz with heq | hz
        · subst z
          exact le_max_left ..
        · exact (hd z hz x).trans (le_max_right ..)
      · intro x
        by_cases H : a c - dist x (p c) ≤ f x
        · rcases he x with hz | ⟨z, hz, eqz⟩
          · exact Or.inl ((max_eq_right H).trans hz)
          · exact Or.inr ⟨z, Finset.mem_insert_of_mem hz, (max_eq_right H).trans eqz⟩
        · exact Or.inr ⟨c, Finset.mem_insert_self .., max_eq_left (le_of_not_ge H)⟩
  choose M hM mdom mhit using fun j : Fin (b^n+1) =>
    envelope (fun c : S => c) (fun c => h c/32) (C.filter (fun c => t c = j))
  have mark (x : S) (hx : x ∈ A) (y : S) (px : 0 < h x)
      (lo : h x/16 ≤ dist x y) (hi : dist x y ≤ K*h x) :
      ∃ j, h x/256 ≤ M j x - M j y := by
    obtain ⟨c, hc, hxc⟩ := cover x hx px
    refine ⟨t c, ?_⟩
    have low := mdom (t c) c (Finset.mem_filter.mpr ⟨hc, rfl⟩) x
    have cL := hlip x c
    have cU := hlip c x
    rw [dist_comm c x] at cU
    have upper : M (t c) y ≤ h x/64 := by
      rcases mhit (t c) y with zero | ⟨z, hz, he⟩
      · linarith
      · obtain ⟨hzC, hcolor⟩ := Finset.mem_filter.mp hz
        by_contra! big
        have cone : h x/64 < h z/32 - dist y z := by linarith only [he, big]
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
  let good (c u : S) : Prop := dist u c ≤ h c/8
  let amp (c : S) (i : Fin m) (u : S) : ℝ := h c/4 + (φ c i u - φ c i c)
  have bounds (c : S) (hc : c ∈ C) (i : Fin m) (u : S) (hu : good c u) :
      h c/8 ≤ amp c i u ∧ amp c i u ≤ 3*h c/8 := by
    have hcc : dist c c ≤ h c/8 := by rw [dist_self]; linarith only [posC c hc]
    have U := hφ c i u c hu hcc
    have V := hφ c i c u hcc hu
    rw [dist_comm c u] at V
    dsimp only [good] at hu
    dsimp only [amp]
    constructor <;> linarith only [U, V, hu]
  let patches (j : Fin (b^n+1)) :=
    (C.product A).filter (fun p => t p.1 = j ∧ good p.1 p.2)
  choose F hF fdom fhit using fun (j : Fin (b^n+1)) (i : Fin m) =>
    envelope (fun p : S × S => p.2) (fun p => amp p.1 i p.2) (patches j)
  have exactAt (c : S) (hc : c ∈ C) (u : S) (hu : u ∈ A)
      (hg : good c u) (i : Fin m) : F (t c) i u = amp c i u := by
    have hp : (c,u) ∈ patches (t c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hu⟩, rfl, hg⟩
    have low := fdom (t c) i (c,u) hp u
    change amp c i u - dist u u ≤ F (t c) i u at low
    simp only [dist_self, sub_zero] at low
    apply le_antisymm _ low
    rcases fhit (t c) i u with zero | ⟨⟨z,v⟩, hp', he⟩
    · linarith only [zero, (bounds c hc i u hg).1, posC c hc]
    · change F (t c) i u = amp z i v - dist u v at he
      obtain ⟨hzv, hcol, hvg⟩ := Finset.mem_filter.mp hp'
      have hz : z ∈ C := (Finset.mem_product.mp hzv).1
      change t z = t c at hcol
      change good z v at hvg
      by_cases hzc : z = c
      · subst z
        have H := hφ c i v u hvg hg
        rw [dist_comm v u] at H
        dsimp only [amp] at he ⊢
        linarith only [he, H]
      · have duv : dist u v ≤ 3*h z/8 := by
          linarith only [he, low, (bounds c hc i u hg).1, (bounds z hz i v hvg).2,
            posC c hc]
        have duz : dist u z ≤ h z/2 := by
          change dist v z ≤ h z/8 at hvg
          linarith only [dist_triangle u v z, hvg, duv]
        have T := dist_triangle c u z
        rw [dist_comm c u] at T
        have U := hlip c z
        have V := hlip z c
        rw [dist_comm z c] at V
        have four : (4 : ℝ) ≤ R := by dsimp [R]; linarith only [hK]
        have Mc := mul_le_mul_of_nonneg_right four (posC c hc).le
        have Mz := mul_le_mul_of_nonneg_right four (posC z hz).le
        change dist u c ≤ h c/8 at hg
        have guard : near c z := by
          dsimp only [near]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [duz, hg, T, U, V, Mc, Mz,
            (posC c hc), (posC z hz)]
        exact (ht c hc z hz (fun e => hzc e.symm) guard hcol.symm).elim
  let G (j : Fin (b^n+1)) (i : Option (Fin m)) : S → ℝ :=
    match i with
    | none => M j
    | some q => F j q
  refine ⟨G, ?_, ?_⟩
  · intro j i
    cases i with
    | none => exact hM j
    | some q => exact hF j q
  · intro x hx y hy px hi
    by_cases small : dist x y ≤ h x/16
    · obtain ⟨c, hc, hxc⟩ := cover x hx px
      have U := hlip x c
      have gx : good c x := by dsimp only [good]; linarith only [hxc, U, px]
      have gy : good c y := by
        have T := dist_triangle y x c
        rw [dist_comm y x] at T
        dsimp only [good]
        linarith only [T, hxc, U, small, px]
      obtain ⟨i, H⟩ := hchart c x y gx gy
      refine ⟨t c, some i, ?_⟩
      change dist x y ≤ max L (256*K) * |F (t c) i x - F (t c) i y|
      rw [exactAt c hc x hx gx i, exactAt c hc y hy gy i]
      rw [show amp c i x - amp c i y = φ c i x - φ c i y by dsimp only [amp]; ring]
      exact H.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
    · obtain ⟨j, H⟩ := mark x hx y px (le_of_not_ge small) hi
      refine ⟨j, none, ?_⟩
      change dist x y ≤ max L (256*K) * |M j x - M j y|
      have B : h x ≤ 256 * |M j x - M j y| := by
        linarith only [H, le_abs_self (M j x - M j y)]
      calc
        dist x y ≤ K*h x := hi
        _ ≤ K*(256*|M j x - M j y|) := mul_le_mul_of_nonneg_left B hK0.le
        _ = (256*K)*|M j x - M j y| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _)
```
