```lean
private theorem sparse_scale_nets {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (C : ℝ) (hC : 0 ≤ C)
    (m : ℕ) (hm : 2 * C < (2 : ℝ)^m) :
    ∃ G : Finset (S × S), G.card ≤ Fintype.card S * b^m ∧
      ∀ t : ℝ, 0 < t → ∃ N : Finset S,
        (∀ x : S, ∃ u ∈ N, dist x u ≤ t) ∧
        ∀ u ∈ N, ∀ v ∈ N, u ≠ v → dist u v ≤ C*t →
          (u,v) ∈ G ∨ (v,u) ∈ G := by
  classical
  let Good (G : Finset (S × S)) (A : Finset S) : Prop :=
    ∀ t : ℝ, 0 < t → ∃ N : Finset S,
      (∀ x : S, ∃ u ∈ N, dist x u ≤ t) ∧
      ∀ u ∈ N, ∀ v ∈ N, u ≠ v → dist u v ≤ C*t →
        (u ∈ A ∧ v ∈ A) ∨ (u,v) ∈ G ∨ (v,u) ∈ G
  have grow : ∀ (n : ℕ) (A : Finset S) (δ : ℝ), A.Nonempty →
      Fintype.card S = A.card + n →
      (∀ x : S, ∃ u ∈ A, dist x u ≤ δ) →
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → δ ≤ dist u v) →
      ∃ G : Finset (S × S), G.card ≤ n * b^m ∧ Good G A := by
    intro n
    induction n with
    | zero =>
      intro A δ _ hcount _ _
      have hall : A = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
          rw [Finset.card_univ]
          omega)
      refine ⟨∅, by simp, fun t ht => ⟨A, ?_, ?_⟩⟩
      · intro x
        exact ⟨x, by simp [hall], by simpa only [dist_self] using ht.le⟩
      · exact fun u hu v hv _ _ => Or.inl ⟨hu,hv⟩
    | succ n ih =>
      intro A δ hA hcount hcov hsep
      obtain ⟨w,hw⟩ : ∃ w : S, w ∉ A := by
        by_contra! hall
        have he : A = Finset.univ := Finset.ext (fun x => by simp [hall x])
        rw [he, Finset.card_univ] at hcount
        omega
      choose a ha hmin using fun x : S => Finset.exists_min_image A (dist x) hA
      obtain ⟨p,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset S)
        (fun x => dist x (a x)) ⟨w, Finset.mem_univ _⟩
      let r := dist p (a p)
      have toR (x : S) : dist x (a x) ≤ r := hmax x (Finset.mem_univ _)
      have hw' : w ≠ a w := by
        intro he
        exact hw (by simpa only [← he] using ha w)
      have hr : 0 < r := (dist_pos.mpr hw').trans_le (toR w)
      have hpr (v : S) (hv : v ∈ A) : r ≤ dist p v := hmin p v hv
      have hpA : p ∉ A := by
        intro h
        have H := hpr p h
        rw [dist_self] at H
        exact (not_le_of_gt hr) H
      have hrδ : r ≤ δ := by
        obtain ⟨u,hu,hd⟩ := hcov p
        exact (hpr u hu).trans hd
      have sep' : ∀ u ∈ insert p A, ∀ v ∈ insert p A, u ≠ v → r ≤ dist u v := by
        intro u hu v hv hne
        rcases Finset.mem_insert.mp hu with hup | huA <;>
          rcases Finset.mem_insert.mp hv with hvp | hvA
        · exact (hne (hup.trans hvp.symm)).elim
        · rw [hup]
          exact hpr v hvA
        · rw [hvp, dist_comm u p]
          exact hpr u huA
        · exact hrδ.trans (hsep u huA v hvA hne)
      have hcins : (insert p A).card = A.card + 1 := by simp [hpA]
      have hnext : Fintype.card S = (insert p A).card + n := by
        rw [hcins]
        omega
      obtain ⟨G,hG,hGood⟩ := ih (insert p A) r ⟨p, by simp⟩ hnext
        (fun x => ⟨a x, Finset.mem_insert.mpr (Or.inr (ha x)), toR x⟩) sep'
      let U := A.filter (fun v => dist p v ≤ C*r)
      have hU : U.card ≤ b^m := by
        apply prism_pack_labels hb (fun x : S => x) (r/2) (by linarith) m p U
        · intro i hi
          have hd : dist p i ≤ C*r := (Finset.mem_filter.mp hi).2
          change dist i p < _
          rw [dist_comm i p]
          exact hd.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right hm hr])
        · intro i hi j hj hij
          have H := hrδ.trans
            (hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
          change 2*(r/2) ≤ dist i j
          linarith only [H]
      let B := U.image (fun v => (p,v))
      refine ⟨G ∪ B, ?_, ?_⟩
      · have hB : B.card ≤ U.card := Finset.card_image_le
        calc
          (G ∪ B).card ≤ G.card + B.card := by apply Finset.card_union_le
          _ ≤ n*b^m + b^m := Nat.add_le_add hG (hB.trans hU)
          _ = (n+1)*b^m := by rw [Nat.add_mul, one_mul]
      · intro t ht
        by_cases hrt : r ≤ t
        · exact ⟨A, fun x => ⟨a x, ha x, (toR x).trans hrt⟩,
            fun u hu v hv _ _ => Or.inl ⟨hu,hv⟩⟩
        obtain ⟨N,hn,hN⟩ := hGood t ht
        have addp (v : S) (hv : v ∈ A) (hd : dist p v ≤ C*t) : (p,v) ∈ G ∪ B := by
          apply Finset.mem_union.mpr ∘ Or.inr
          exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
            ⟨hv, hd.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hrt) hC)⟩, rfl⟩
        refine ⟨N,hn,?_⟩
        intro u hu v hv huv hd
        rcases hN u hu v hv huv hd with ⟨hua,hva⟩ | he | he
        · rcases Finset.mem_insert.mp hua with hup | huA <;>
            rcases Finset.mem_insert.mp hva with hvp | hvA
          · exact (huv (hup.trans hvp.symm)).elim
          · rw [hup] at hd ⊢
            exact Or.inr (Or.inl (addp v hvA hd))
          · rw [hvp] at hd ⊢
            exact Or.inr (Or.inr (addp u huA ((dist_comm p u).le.trans hd)))
          · exact Or.inl ⟨huA,hvA⟩
        · exact Or.inr (Or.inl (Finset.mem_union.mpr (Or.inl he)))
        · exact Or.inr (Or.inr (Finset.mem_union.mpr (Or.inl he)))
  by_cases hs : Nonempty S
  · obtain ⟨o⟩ := hs
    obtain ⟨p,_,hp⟩ := Finset.exists_max_image (Finset.univ : Finset S)
      (fun x => dist x o) ⟨o, Finset.mem_univ _⟩
    have cnt : 1 ≤ Fintype.card S := by
      simpa only [Finset.card_singleton, Finset.card_univ] using
        Finset.card_le_card (Finset.subset_univ ({o} : Finset S))
    obtain ⟨G,hG,hN⟩ := grow (Fintype.card S - 1) {o} (dist p o) ⟨o, by simp⟩
      (by simp only [Finset.card_singleton]; omega)
      (fun x => ⟨o, by simp, hp x (Finset.mem_univ _)⟩) (by simp)
    refine ⟨G,hG.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)),?_⟩
    intro t ht
    obtain ⟨N,hc,hn⟩ := hN t ht
    refine ⟨N,hc,?_⟩
    intro u hu v hv huv hd
    rcases hn u hu v hv huv hd with ⟨hu',hv'⟩ | he
    · exact (huv ((Finset.mem_singleton.mp hu').trans (Finset.mem_singleton.mp hv').symm)).elim
    · exact he
  · exact ⟨∅, by simp, fun t _ => ⟨∅, fun x => (hs ⟨x⟩).elim, fun u => (hs ⟨u⟩).elim⟩⟩

private theorem sparse_dist_compare {Z : Type*} [PseudoMetricSpace Z] (x y u v : Z) :
    dist x y ≤ dist u v + (dist x u + dist y v) := by
  have H := dist_triangle u v y
  rw [dist_comm v y] at H
  linarith only [H, dist_triangle x u y]

private theorem sparse_chart_transfer {X : Type*} [MetricSpace X] [Fintype X]
    {D : ℝ} (hD : 1 ≤ D) {G : Finset (X × X)}
    (rep : ∀ x y : X, x ≠ y → ∃ u v : X, ((u,v) ∈ G ∨ (v,u) ∈ G) ∧
      4*(D+1)*(dist x u + dist y v) ≤ dist x y)
    {Y : Type*} [PseudoMetricSpace Y] (f : X → Y)
    (edge : ∀ e ∈ G, dist e.1 e.2 ≤ dist (f e.1) (f e.2) ∧
      dist (f e.1) (f e.2) ≤ D * dist e.1 e.2) :
    ∀ x y : X, dist x y / 2 ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ 2*D*dist x y := by
  classical
  have step (x y : X) (hne : x ≠ y)
      (small : ∀ z w : X, dist z w < dist x y → dist (f z) (f w) ≤ 2*D*dist z w) :
      dist x y / 2 ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ 2*D*dist x y := by
    obtain ⟨u,v,hev,hd⟩ := rep x y hne
    have euv : dist u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ D*dist u v := by
      rcases hev with h | h
      · exact edge _ h
      · rw [dist_comm u v, dist_comm (f u) (f v)]
        exact edge _ h
    have hD₀ : 0 ≤ D := by linarith
    have hx : 0 ≤ dist x u := dist_nonneg
    have hy : 0 ≤ dist y v := dist_nonneg
    have hDe := mul_nonneg hD₀ (add_nonneg hx hy)
    have hshort : dist x u + dist y v < dist x y := by
      nlinarith only [hd, dist_pos.mpr hne, hDe]
    have hferr := add_le_add (small x u (by linarith only [hy,hshort]))
      (small y v (by linarith only [hx,hshort]))
    have A := sparse_dist_compare x y u v
    have B := sparse_dist_compare u v x y
    rw [dist_comm u x, dist_comm v y] at B
    have A' := sparse_dist_compare (f x) (f y) (f u) (f v)
    have B' := sparse_dist_compare (f u) (f v) (f x) (f y)
    rw [dist_comm (f u) (f x), dist_comm (f v) (f y)] at B'
    constructor
    · nlinarith only [A, B', hferr, euv.1, hd, hx, hy]
    · have hthree : 3*(dist x u + dist y v) ≤ dist x y := by
        nlinarith only [hd,hDe,hx,hy]
      nlinarith only [A', euv.2, hferr, mul_le_mul_of_nonneg_left B hD₀,
        mul_le_mul_of_nonneg_left hthree hD₀]
  have upper (x y : X) : dist (f x) (f y) ≤ 2*D*dist x y := by
    by_contra hn
    let W := (Finset.univ : Finset (X × X)).filter
      (fun e => 2*D*dist e.1 e.2 < dist (f e.1) (f e.2))
    have hxy : (x,y) ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hn⟩
    obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image W
      (fun e => dist e.1 e.2) ⟨_,hxy⟩
    have bad : 2*D*dist q.1 q.2 < dist (f q.1) (f q.2) := (Finset.mem_filter.mp hq).2
    have hne : q.1 ≠ q.2 := by intro he; simp [he] at bad
    apply not_le_of_gt bad
    refine (step q.1 q.2 hne ?_).2
    intro z w hd
    by_contra h
    have hz : (z,w) ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h⟩
    exact (not_le_of_gt hd) (hmin _ hz)
  intro x y
  by_cases h : x = y
  · subst y
    simp
  · exact step x y h (fun z w _ => upper z w)

-- The map need only satisfy the two distance inequalities on G.
theorem sparse_finite_chart_test {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (D : ℝ) (hD : 1 ≤ D)
    (m : ℕ) (hm : 16*(D+1) + 4 < (2 : ℝ)^m) :
    ∃ G : Finset (S × S), G.card ≤ Fintype.card S * b^m ∧
      ∀ (Y : Type*) [PseudoMetricSpace Y] (f : S → Y),
        (∀ e ∈ G, dist e.1 e.2 ≤ dist (f e.1) (f e.2) ∧
          dist (f e.1) (f e.2) ≤ D*dist e.1 e.2) →
        ∀ x y : S, dist x y / 2 ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ 2*D*dist x y := by
  classical
  let L := 8*(D+1)
  have hL : 0 < L := by dsimp [L]; linarith
  obtain ⟨G,hG,net⟩ := sparse_scale_nets hb (L+2) (by linarith) m
    (by dsimp only [L]; linarith only [hm])
  refine ⟨G,hG,?_⟩
  intro Y _ f hedge
  refine sparse_chart_transfer (G := G) hD ?_ f hedge
  intro x y hne
  let t := dist x y / L
  have ht : 0 < t := div_pos (dist_pos.mpr hne) hL
  have heq : L*t = dist x y := by
    dsimp only [t]
    field_simp [ne_of_gt hL] <;> ring
  obtain ⟨N,cover,edges⟩ := net t ht
  obtain ⟨u,hu,hx⟩ := cover x
  obtain ⟨v,hv,hy⟩ := cover y
  have huv : u ≠ v := by
    intro he
    subst v
    have H := dist_triangle x u y
    rw [dist_comm u y] at H
    have hbig : 2*t < L*t := mul_lt_mul_of_pos_right (by dsimp only [L]; linarith) ht
    linarith only [H,hx,hy,hbig,heq]
  have hd : dist u v ≤ (L+2)*t := by
    have H := dist_triangle u x v
    rw [dist_comm u x] at H
    nlinarith only [H, dist_triangle x y v, hx, hy, heq]
  refine ⟨u,v,edges u hu v hv huv hd,?_⟩
  have H := mul_le_mul_of_nonneg_left (add_le_add hx hy)
    (show (0 : ℝ) ≤ 4*(D+1) by linarith)
  dsimp only [L] at heq
  nlinarith only [H,heq]
```
