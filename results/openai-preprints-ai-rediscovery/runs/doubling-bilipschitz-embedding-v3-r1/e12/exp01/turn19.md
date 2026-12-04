```lean
namespace SparsePeel

theorem signed_peel_levels {X I : Type*} [PseudoMetricSpace X]
    (s : ℕ) (v : X → I → ℝ) (A : X → Finset I)
    (card : ∀ x, (A x).card ≤ s)
    (outside : ∀ x i, i ∉ A x → v x i = 0)
    (coord : ∀ x y i, |v x i - v y i| ≤ dist x y) :
    ∃ F : Option (Fin s × Bool) → X → ℝ,
      (∀ j x y, |F j x - F j y| ≤ dist x y) ∧
      ∀ x i, ∃ j, F j x = v x i := by
  classical
  let mag (x : X) (i : I) := |v x i|
  let band (x : X) (r : ℝ) := (A x).filter fun i => r ≤ mag x i
  let cand (k : Fin s) (x : X) := insert (0 : ℝ)
    (((A x).filter fun i => k.val < (band x (mag x i)).card).image (mag x))
  have ne (k : Fin s) (x : X) : (cand k x).Nonempty :=
    ⟨0, Finset.mem_insert_self ..⟩
  let top (k : Fin s) (x : X) := (cand k x).max' (ne k x)
  have nonneg (k : Fin s) (x : X) : 0 ≤ top k x :=
    Finset.le_max' _ _ (Finset.mem_insert_self ..)
  have tally (k : Fin s) (x : X) (hp : 0 < top k x) :
      k.val < (band x (top k x)).card := by
    have hm : top k x ∈ cand k x := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hm with he | hmem
    · exact (hp.ne' he).elim
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
      rw [← he]
      exact (Finset.mem_filter.mp hi).2
  have dominate (k : Fin s) (x : X) (r : ℝ) (hm : k.val < (band x r).card) :
      r ≤ top k x := by
    have hne : (band x r).Nonempty :=
      Finset.card_pos.mp ((Nat.zero_le k.val).trans_lt hm)
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (band x r) (mag x) hne
    have sub : band x r ⊆ band x (mag x i) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hmin j hj⟩
    have hgood : mag x i ∈ cand k x :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, hm.trans_le (Finset.card_le_card sub)⟩))
    exact (Finset.mem_filter.mp hi).2.trans (Finset.le_max' _ _ hgood)
  have magLip (x y : X) (i : I) : mag x i ≤ mag y i + dist x y := by
    have h := abs_add_le (v x i - v y i) (v y i)
    rw [sub_add_cancel] at h
    dsimp only [mag]
    linarith only [h, coord x y i]
  have shift (k : Fin s) (x y : X) : top k x ≤ top k y + dist x y := by
    by_cases close : dist x y < top k x
    · let r := top k x - dist x y
      have hr : 0 < r := sub_pos.mpr close
      have sub : band x (top k x) ⊆ band y r := by
        intro i hi
        have hmag : r ≤ mag y i := by
          dsimp only [r]
          linarith only [(Finset.mem_filter.mp hi).2, magLip x y i]
        apply Finset.mem_filter.mpr
        refine ⟨?_, hmag⟩
        by_contra h
        have hz : mag y i = 0 := by simp [mag, outside y i h]
        linarith only [hr, hmag, hz]
      have h := dominate k y r
        ((tally k x (dist_nonneg.trans_lt close)).trans_le (Finset.card_le_card sub))
      dsimp only [r] at h
      linarith only [h]
    · linarith only [le_of_not_gt close, nonneg k y]
  have lip (k : Fin s) (x y : X) : |top k x - top k y| ≤ dist x y := by
    have h := shift k y x
    rw [dist_comm y x] at h
    exact abs_le.mpr ⟨by linarith only [h], by linarith only [shift k x y]⟩
  have attained (x : X) (i : I) (hn : v x i ≠ 0) : ∃ k, top k x = mag x i := by
    have hi : i ∈ A x := by
      by_contra h
      exact hn (outside x i h)
    let G := (A x).filter fun j => mag x i < mag x j
    have hiG : i ∉ G := by simp [G]
    have sub : insert i G ⊆ band x (mag x i) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with he | hG
      · subst j
        exact Finset.mem_filter.mpr ⟨hi, le_rfl⟩
      · obtain ⟨hjA, hgt⟩ := Finset.mem_filter.mp hG
        exact Finset.mem_filter.mpr ⟨hjA, hgt.le⟩
    have count : G.card + 1 ≤ (band x (mag x i)).card := by
      simpa only [Finset.card_insert_of_notMem hiG] using Finset.card_le_card sub
    have cap : (band x (mag x i)).card ≤ s :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (card x)
    let k : Fin s := ⟨G.card, by omega⟩
    refine ⟨k, le_antisymm ?_ (dominate k x _ count)⟩
    by_contra! h
    have sub' : band x (top k x) ⊆ G := by
      intro j hj
      obtain ⟨hjA, hjm⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjA, h.trans_le hjm⟩
    have hk := tally k x ((abs_nonneg (v x i)).trans_lt h)
    exact (Nat.not_lt_of_ge (Finset.card_le_card sub')) hk
  let F : Option (Fin s × Bool) → X → ℝ
    | none => fun _ => 0
    | some (k, false) => top k
    | some (k, true) => fun x => -top k x
  refine ⟨F, ?_, ?_⟩
  · intro j x y
    rcases j with _ | ⟨k, b⟩
    · simp [F]
    · cases b with
      | false => exact lip k x y
      | true =>
        change |(-top k x) - (-top k y)| ≤ dist x y
        rw [neg_sub_neg, abs_sub_comm]
        exact lip k x y
  · intro x i
    by_cases hz : v x i = 0
    · exact ⟨none, hz.symm⟩
    obtain ⟨k, hk⟩ := attained x i hz
    change top k x = |v x i| at hk
    rcases lt_or_gt_of_ne hz with hn | hp
    · refine ⟨some (k, true), ?_⟩
      change -top k x = v x i
      rw [hk, abs_of_neg hn, neg_neg]
    · exact ⟨some (k, false), hk.trans (abs_of_pos hp)⟩

theorem peel_gap_dichotomy {J : Type*} (P Q : J → ℝ) (j k : J) :
    (∃ i, |P j - Q k| ≤ 4 * |P i - Q i|) ∨
      (3/4 : ℝ)*|P j - Q k| ≤ min |P j - P k| |Q j - Q k| ∧
      max |P j - P k| |Q j - Q k| ≤ (5/4 : ℝ)*|P j - Q k| := by
  by_cases H : ∃ i, |P j - Q k| ≤ 4 * |P i - Q i|
  · exact Or.inl H
  right
  have small (i : J) : 4 * |P i - Q i| < |P j - Q k| :=
    lt_of_not_ge (fun h => H ⟨i,h⟩)
  have loP := abs_sub_le (P j) (P k) (Q k)
  have loQ := abs_sub_le (P j) (Q j) (Q k)
  have hiP := abs_sub_le (P j) (Q k) (P k)
  rw [abs_sub_comm (Q k) (P k)] at hiP
  have hiQ := abs_sub_le (Q j) (P j) (Q k)
  rw [abs_sub_comm (Q j) (P j)] at hiQ
  exact ⟨le_min (by linarith only [loP, small k]) (by linarith only [loQ, small j]),
    max_le (by linarith only [hiP, small k]) (by linarith only [hiQ, small j])⟩

theorem flat_palette_chart {X J : Type*} [PseudoMetricSpace X] {m : ℕ}
    (F : J → X → ℝ) (lip : ∀ j x y, |F j x - F j y| ≤ dist x y)
    (A : ℝ) (hA : 0 < A)
    (cross : ∀ x y, ∃ j k, |F j x - F k y| ≤ dist x y ∧
      dist x y ≤ A * |F j x - F k y|)
    (nets : ∀ r : X → ℝ, (∀ x y, 8*(r x - r y) ≤ dist x y) →
      ∃ G : Fin m → X → ℝ, (∀ i x y, |G i x - G i y| ≤ dist x y) ∧
      ∀ x y, 0 < r x → r x ≤ r y → 8*r x ≤ dist x y → dist x y ≤ 32*A*r x →
        ∃ i, 2*r x ≤ |G i x - G i y|) :
    ∃ G : J ⊕ ((J × J) × Fin m) → X → ℝ,
      (∀ i x y, |G i x - G i y| ≤ dist x y) ∧
      ∀ x y, ∃ i, dist x y ≤ 16*A * |G i x - G i y| := by
  classical
  let r (p : J × J) (x : X) := |F p.1 x - F p.2 x| / 16
  have slow (p : J × J) (x y : X) : 8*(r p x - r p y) ≤ dist x y := by
    have h₁ := abs_sub_le (F p.1 x) (F p.1 y) (F p.2 x)
    have h₂ := abs_sub_le (F p.1 y) (F p.2 y) (F p.2 x)
    dsimp only [r]
    have h₃ := lip p.2 y x
    rw [dist_comm y x] at h₃
    linarith only [h₁, h₂, lip p.1 x y, h₃]
  choose B hB detect using fun p => nets (r p) (slow p)
  let G : J ⊕ ((J × J) × Fin m) → X → ℝ := Sum.elim F fun z => B z.1 z.2
  refine ⟨G, ?_, ?_⟩
  · intro i
    rcases i with j | ⟨p,t⟩
    · exact lip j
    · exact hB p t
  · intro x y
    obtain ⟨j, k, upper, lower⟩ := cross x y
    let d := |F j x - F k y|
    change d ≤ dist x y at upper
    change dist x y ≤ A*d at lower
    rcases peel_gap_dichotomy (fun i => F i x) (fun i => F i y) j k with ⟨i, hi⟩ | ⟨lo, hi⟩
    · refine ⟨Sum.inl i, ?_⟩
      change dist x y ≤ 16*A*|F i x - F i y|
      change d ≤ 4*|F i x - F i y| at hi
      linarith only [lower, mul_le_mul_of_nonneg_left hi hA.le,
        mul_nonneg hA.le (abs_nonneg (F i x - F i y))]
    · by_cases hd : d = 0
      · refine ⟨Sum.inl j, ?_⟩
        rw [hd, mul_zero] at lower
        exact lower.trans (by positivity)
      have hd' : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
      have had : 0 ≤ A*d := mul_nonneg hA.le hd'.le
      let p : J × J := (j,k)
      have bounds (z : X) (hz : z = x ∨ z = y) :
          3*d/4 ≤ 16*r p z ∧ 16*r p z ≤ 5*d/4 := by
        rcases hz with rfl | rfl
        · dsimp only [r, p, d]
          constructor
          · linarith only [lo.trans (min_le_left ..)]
          · linarith only [(le_max_left ..).trans hi]
        · dsimp only [r, p, d]
          constructor
          · linarith only [lo.trans (min_le_right ..)]
          · linarith only [(le_max_right ..).trans hi]
      have useNet (z w : X) (eqd : dist z w = dist x y) (hz : z = x ∨ z = y)
          (ord : r p z ≤ r p w) : ∃ i, dist x y ≤ 16*A*|B p i z - B p i w| := by
        obtain ⟨lb, ub⟩ := bounds z hz
        have lu := mul_le_mul_of_nonneg_left lb hA.le
        obtain ⟨i, sep⟩ := detect p z w (by linarith only [lb, hd']) ord
          (by linarith only [eqd, upper, ub, hd'])
          (by linarith only [eqd, lower, lu, had])
        refine ⟨i, ?_⟩
        linarith only [lower, lu, mul_le_mul_of_nonneg_left sep hA.le, had]
      rcases le_total (r p x) (r p y) with h | h
      · obtain ⟨i, hdet⟩ := useNet x y rfl (Or.inl rfl) h
        exact ⟨Sum.inr (p,i), hdet⟩
      · obtain ⟨i, hdet⟩ := useNet y x (dist_comm y x) (Or.inr rfl) h
        rw [abs_sub_comm (B p i y) (B p i x)] at hdet
        exact ⟨Sum.inr (p,i), hdet⟩

theorem adaptive_net {X : Type*} [PseudoMetricSpace X] (A : Finset X)
    (r : X → ℝ) (hr : ∀ x ∈ A, 0 < r x)
    (slow : ∀ x y, 8 * (r x - r y) ≤ dist x y) :
    ∃ N : Finset X, N ⊆ A ∧
      (∀ x ∈ N, ∀ y ∈ N, x ≠ y → max (r x) (r y) ≤ dist x y) ∧
      ∀ x ∈ A, ∃ c ∈ N, dist x c ≤ 2*r x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert x A hx ih =>
    obtain ⟨N, hN, sep, cov⟩ := ih (fun z hz => hr z (Finset.mem_insert_of_mem hz))
    have rx := hr x (Finset.mem_insert_self x A)
    by_cases H : ∃ c ∈ N, dist x c < max (r x) (r c)
    · obtain ⟨c, hc, hxc⟩ := H
      have near : dist x c ≤ 2*r x := by
        rcases le_total (r c) (r x) with h | h
        · rw [max_eq_left h] at hxc
          linarith
        · rw [max_eq_right h] at hxc
          have t := slow c x
          rw [dist_comm c x] at t
          linarith
      refine ⟨N, fun z hz => Finset.mem_insert_of_mem (hN hz), sep, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with he | hzA
      · subst z
        exact ⟨c, hc, near⟩
      · exact cov z hzA
    · have cross (c : X) (hc : c ∈ N) : max (r x) (r c) ≤ dist x c :=
        le_of_not_gt (fun h => H ⟨c, hc, h⟩)
      refine ⟨insert x N, Finset.insert_subset_insert _ hN, ?_, ?_⟩
      · intro z hz w hw hne
        rcases Finset.mem_insert.mp hz with he | hzN
        · subst z
          rcases Finset.mem_insert.mp hw with he | hwN
          · exact (hne he.symm).elim
          · exact cross w hwN
        · rcases Finset.mem_insert.mp hw with he | hwN
          · subst w
            rw [max_comm (r z) (r x), dist_comm z x]
            exact cross z hzN
          · exact sep z hzN w hwN hne
      · intro z hz
        rcases Finset.mem_insert.mp hz with he | hzA
        · subst z
          exact ⟨x, Finset.mem_insert_self .., by simpa using (by linarith : 0 ≤ 2*r x)⟩
        · obtain ⟨c, hc, hzc⟩ := cov z hzA
          exact ⟨c, Finset.mem_insert_of_mem hc, hzc⟩

theorem color_finite_net {X : Type*} (N : Finset X) (M : ℕ)
    (R : X → X → Prop) [DecidableRel R] (sym : ∀ x y, R x y → R y x)
    (degree : ∀ x ∈ N, (N.filter (R x)).card ≤ M) :
    ∃ f : X → Fin (M+1), ∀ x ∈ N, ∀ y ∈ N, x ≠ y → R x y → f x ≠ f y := by
  classical
  have aux (A : Finset X) (hA : A ⊆ N) :
      ∃ f : X → Fin (M+1), ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y → f x ≠ f y := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a A ha ih =>
      have hAN : A ⊆ N := fun _ hz => hA (Finset.mem_insert_of_mem hz)
      obtain ⟨g, hg⟩ := ih hAN
      let F := (N.filter (R a)).image g
      have hF : F.card ≤ M :=
        Finset.card_image_le.trans (degree a (hA (Finset.mem_insert_self ..)))
      have free : ∃ t : Fin (M+1), t ∉ F := by
        by_contra! H
        have T := Finset.card_le_card
          (show (Finset.univ : Finset (Fin (M+1))) ⊆ F from fun t _ => H t)
        simp only [Finset.card_univ, Fintype.card_fin] at T
        omega
      obtain ⟨t, ht⟩ := free
      have avoid (y : X) (hy : y ∈ A) (hay : R a y) : t ≠ g y := by
        intro he
        apply ht
        rw [he]
        exact Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨hAN hy, hay⟩)
      refine ⟨fun x => if x = a then t else g x, ?_⟩
      intro x hx y hy hne hxy
      by_cases he : x = a
      · subst x
        have hy' : y ≠ a := Ne.symm hne
        simpa [hy'] using avoid y ((Finset.mem_insert.mp hy).resolve_left hy') hxy
      · have hx' := (Finset.mem_insert.mp hx).resolve_left he
        by_cases hf : y = a
        · subst y
          simpa [he] using Ne.symm (avoid x hx' (sym x a hxy))
        · simpa [he, hf] using hg x hx' y ((Finset.mem_insert.mp hy).resolve_left hf) hne hxy
  exact aux N (fun _ hz => hz)

theorem net_distance_scalar {X : Type*} [PseudoMetricSpace X] (A : Finset X) :
    ∃ g : X → ℝ, (∀ x y, |g x - g y| ≤ dist x y) ∧
      (∀ x c, c ∈ A → g x ≤ dist x c) ∧
      (A.Nonempty → ∀ x, ∃ c ∈ A, dist x c = g x) := by
  classical
  by_cases ha : A.Nonempty
  · choose f hf hmin using fun x : X => Finset.exists_min_image A (dist x) ha
    have one (x y : X) : dist x (f x) - dist y (f y) ≤ dist x y := by
      linarith only [hmin x (f y) (hf y), dist_triangle x y (f y)]
    refine ⟨fun x => dist x (f x), ?_, fun x c hc => hmin x c hc,
      fun _ x => ⟨f x, hf x, rfl⟩⟩
    intro x y
    have rev := one y x
    rw [dist_comm y x] at rev
    exact abs_le.mpr ⟨by linarith only [rev], one x y⟩
  · exact ⟨fun _ => 0, by simp [dist_nonneg], fun _ c hc => (ha ⟨c, hc⟩).elim,
      fun h => (ha h).elim⟩

theorem colored_detectors {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (N : Finset X) (r : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (slow : ∀ x y, 8*(r x - r y) ≤ dist x y)
    (cover : ∀ x, 0 < r x → ∃ c ∈ N, dist x c ≤ 2*r x)
    (f : X → Fin m)
    (proper : ∀ c ∈ N, ∀ w ∈ N, c ≠ w →
      dist c w ≤ 2*(L+6)*min (r c) (r w) → f c ≠ f w) :
    ∃ G : Fin m → X → ℝ, (∀ t x y, |G t x - G t y| ≤ dist x y) ∧
      ∀ x y, 0 < r x → r x ≤ r y → 8*r x ≤ dist x y → dist x y ≤ L*r x →
        ∃ t, 2*r x ≤ |G t x - G t y| := by
  classical
  let A (t : Fin m) := N.filter fun c => f c = t
  choose G hG hle hreal using fun t => net_distance_scalar (A t)
  refine ⟨G, hG, ?_⟩
  intro x y hr hxy hlo hhi
  obtain ⟨c, hc, hxc⟩ := cover x hr
  have hcA : c ∈ A (f c) := Finset.mem_filter.mpr ⟨hc, rfl⟩
  have left := hle (f c) x c hcA
  have right : 4*r x ≤ G (f c) y := by
    by_contra! H
    obtain ⟨w, hwA, he⟩ := hreal (f c) ⟨c, hcA⟩ y
    obtain ⟨hw, hwf⟩ := Finset.mem_filter.mp hwA
    have hyw : dist y w < 4*r x := he.trans_lt H
    have hne : c ≠ w := by
      intro eq
      subst w
      have T := dist_triangle x c y
      rw [dist_comm c y] at T
      linarith only [hr, T, hxc, hyw, hlo]
    have hmin : r x/2 ≤ min (r c) (r w) :=
      le_min (by linarith only [slow x c, hxc, hr])
        (by linarith only [slow y w, hyw, hxy])
    have prod := mul_le_mul_of_nonneg_left hmin (by linarith : 0 ≤ 2*(L+6))
    have T := dist_triangle c x w
    rw [dist_comm c x] at T
    exact (proper c hc w hw hne (by
      linarith only [prod, T, dist_triangle x y w, hxc, hhi, hyw])) hwf.symm
  exact ⟨f c, by linarith only [left, hxc, right, neg_abs_le (G (f c) x - G (f c) y)]⟩

theorem radius_nets {S : Set RealL2} [Fintype S] {b n : ℕ}
    (hb : DoublingAtMost S b) (L : ℝ) (hL : 0 ≤ L)
    (hn : 2*(2*(L+6)+1)^2 ≤ (2:ℝ)^n)
    (r : S → ℝ) (slow : ∀ x y, 8*(r x - r y) ≤ dist x y) :
    ∃ G : Fin (b^n+1) → S → ℝ, (∀ i x y, |G i x - G i y| ≤ dist x y) ∧
      ∀ x y, 0 < r x → r x ≤ r y → 8*r x ≤ dist x y → dist x y ≤ L*r x →
        ∃ i, 2*r x ≤ |G i x - G i y| := by
  classical
  let A := Finset.univ.filter fun x : S => 0 < r x
  have posA (x : S) : x ∈ A ↔ 0 < r x := by simp [A]
  obtain ⟨N, hNA, sep, cov⟩ := adaptive_net A r (fun x hx => (posA x).mp hx) slow
  let Q : ℝ := 2*(L+6)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  change 2*(Q+1)^2 ≤ (2:ℝ)^n at hn
  let R (x y : S) := dist x y ≤ Q * min (r x) (r y)
  have sym (x y : S) (H : R x y) : R y x := by
    change dist y x ≤ Q * min (r y) (r x)
    rw [dist_comm y x, min_comm (r y) (r x)]
    exact H
  have degree (c : S) (hc : c ∈ N) : (N.filter (R c)).card ≤ b^n := by
    let e := r c / (2*(Q+1))
    have hr := (posA c).mp (hNA hc)
    have hq : 0 < Q+1 := by linarith
    have he : 0 < e := div_pos hr (by positivity)
    have heq : 2*e = r c / (Q+1) := by dsimp only [e]; field_simp
    have scale : Q*r c < (2:ℝ)^n * e := by
      dsimp only [e]
      rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < 2*(Q+1))]
      nlinarith only [mul_le_mul_of_nonneg_right hn hr.le, mul_pos hq hr]
    apply prism_pack_labels hb (fun z : S => z) e he n c (N.filter (R c))
    · intro z hz
      have hcz : dist c z ≤ Q*min (r c) (r z) := (Finset.mem_filter.mp hz).2
      change dist z c < _
      rw [dist_comm z c]
      exact (hcz.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hQ)).trans_lt scale
    · intro z hz w hw hne
      have hcz : dist c z ≤ Q*min (r c) (r z) := (Finset.mem_filter.mp hz).2
      have bound := hcz.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hQ)
      have lip : r c ≤ r z + dist c z := by
        linarith only [slow c z, dist_nonneg (x := c) (y := z)]
      have low : r c / (Q+1) ≤ r z := by
        apply (div_le_iff₀ hq).mpr
        linarith only [bound, lip]
      rw [heq]
      exact low.trans ((le_max_left ..).trans
        (sep z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1 hne))
  obtain ⟨f, hf⟩ := color_finite_net N (b^n) R sym degree
  exact colored_detectors N r L hL slow (fun x hx => cov x ((posA x).mpr hx)) f hf

private theorem at_fin_sum (A : Finset ℕ) (g : ℕ → RealL2) (j : ℕ) :
    (∑ i ∈ A, g i : RealL2) j = ∑ i ∈ A, (g i) j := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change (g i) j + (∑ n ∈ A, g n : RealL2) j = _
    rw [ih]

private theorem finite_single_expansion (z : RealL2) (A : Finset ℕ)
    (hz : ∀ i ∉ A, z i = 0) :
    z = ∑ i ∈ A, (lp.single 2 i (z i) : RealL2) := by
  classical
  apply Subtype.ext
  funext j
  change z j = (∑ i ∈ A, (lp.single 2 i (z i) : RealL2)) j
  rw [at_fin_sum]
  simp only [lp.single_apply]
  by_cases hj : j ∈ A
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · exact fun h => (h hj).elim
  · rw [hz j hj]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hne : j ≠ i := fun e => hj (e ▸ hi)
    simp [Pi.single_eq_of_ne hne]

private theorem coord_le_dist (x y : RealL2) (j : ℕ) : |x j - y j| ≤ dist x y := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (x-y) j

theorem sparse_coordinate_witness (x y : RealL2) (s : ℕ) (B D : Finset ℕ)
    (hB : B.card ≤ s) (hD : D.card ≤ s)
    (hx : ∀ i ∉ B, x i = 0) (hy : ∀ i ∉ D, y i = 0) :
    ∃ j : ℕ, |x j - y j| ≤ dist x y ∧ dist x y ≤ (2*(s:ℝ)+1)*|x j - y j| := by
  classical
  let U := B ∪ D
  let z := x-y
  have hz (i : ℕ) (hi : i ∉ U) : z i = 0 := by
    change x i - y i = 0
    rw [hx i (fun h => hi (Finset.mem_union.mpr (Or.inl h))),
      hy i (fun h => hi (Finset.mem_union.mpr (Or.inr h))), sub_self]
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (insert (0:ℕ) U)
    (fun i => |x i - y i|) ⟨0, Finset.mem_insert_self ..⟩
  have hcNat : U.card ≤ 2*s := (Finset.card_union_le B D).trans (by omega)
  have hc : (U.card : ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast hcNat
  refine ⟨j, coord_le_dist x y j, ?_⟩
  calc
    dist x y = ‖z‖ := dist_eq_norm x y
    _ = ‖∑ i ∈ U, (lp.single 2 i (z i) : RealL2)‖ :=
      congrArg (fun w : RealL2 => ‖w‖) (finite_single_expansion z U hz)
    _ ≤ ∑ i ∈ U, ‖(lp.single 2 i (z i) : RealL2)‖ := norm_sum_le ..
    _ ≤ ∑ _i ∈ U, |x j - y j| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
      exact hj i (Finset.mem_insert_of_mem hi)
    _ = (U.card : ℝ)*|x j - y j| := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc]) (abs_nonneg _)

theorem euclidean_of_scalars {X : Type*} [PseudoMetricSpace X] {m : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (G : Fin m → X → ℝ)
    (hG : ∀ i x y, |G i x - G i y| ≤ dist x y)
    (hdet : ∀ x y, ∃ i, dist x y ≤ C * |G i x - G i y|) :
    ∃ F : X → EuclideanSpace ℝ (Fin m), ∀ x y,
      dist x y ≤ C * dist (F x) (F y) ∧
        dist (F x) (F y) ≤ Real.sqrt (m : ℝ) * dist x y := by
  let F (x : X) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => G i x
  refine ⟨F, ?_⟩
  intro x y
  let d (i : Fin m) := |G i x - G i y|
  have form : dist (F x) (F y) = Real.sqrt (∑ i, d i ^ 2) := by
    rw [EuclideanSpace.dist_eq]
    rfl
  rw [form]
  constructor
  · obtain ⟨i, hi⟩ := hdet x y
    apply hi.trans (mul_le_mul_of_nonneg_left _ hC)
    change d i ≤ Real.sqrt (∑ j, d j ^ 2)
    have sub : d i ^ 2 ≤ ∑ j, d j ^ 2 :=
      Finset.single_le_sum (f := fun j => d j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.sqrt_sq (show 0 ≤ d i from abs_nonneg _)] using Real.sqrt_le_sqrt sub
  · have sub : (∑ i, d i ^ 2) ≤ (m : ℝ) * (dist x y)^2 := calc
      _ ≤ ∑ _i : Fin m, (dist x y)^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (abs_nonneg _) (hG i x y) 2
      _ = _ := by simp
    simpa only [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq dist_nonneg] using
      Real.sqrt_le_sqrt sub

theorem flat_finite_uniform (b s : ℕ) :
    ∃ k : ℕ, ∀ (S : Set RealL2) [Fintype S], DoublingAtMost S b →
      (∀ x : S, ∃ B : Finset ℕ, B.card ≤ s ∧ ∀ i ∉ B, (x : RealL2) i = 0) →
      ∃ f : S → EuclideanSpace ℝ (Fin k), ∀ x y,
        dist x y ≤ (16*(2*(s:ℝ)+1))*dist (f x) (f y) ∧
        dist (f x) (f y) ≤ Real.sqrt (k:ℝ)*dist x y := by
  classical
  let A : ℝ := 2*(s:ℝ)+1
  let L : ℝ := 32*A
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (2*(2*(L+6)+1)^2)
  have powBound (i : ℕ) : (i:ℝ)+1 ≤ (2:ℝ)^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, Nat.cast_nonneg (α := ℝ) i]
  have scale : 2*(2*(L+6)+1)^2 ≤ (2:ℝ)^n := by linarith only [hn, powBound n]
  let J := Option (Fin s × Bool)
  let R := J ⊕ ((J × J) × Fin (b^n+1))
  let k := Fintype.card R
  refine ⟨k, ?_⟩
  intro S _ hb sparse
  choose B hcard hout using sparse
  let v (x : S) (i : ℕ) := (x : RealL2) i
  obtain ⟨F, hF, attain⟩ := signed_peel_levels s v B hcard hout
    (fun x y i => coord_le_dist x.val y.val i)
  have cross (x y : S) : ∃ j l, |F j x - F l y| ≤ dist x y ∧
      dist x y ≤ A*|F j x - F l y| := by
    obtain ⟨i, hi, hd⟩ := sparse_coordinate_witness x.val y.val s
      (B x) (B y) (hcard x) (hcard y) (hout x) (hout y)
    obtain ⟨j, hj⟩ := attain x i
    obtain ⟨l, hl⟩ := attain y i
    refine ⟨j, l, ?_⟩
    rw [hj, hl]
    exact ⟨hi, hd⟩
  obtain ⟨G, lip, det⟩ := flat_palette_chart (m := b^n+1) F hF A hA cross
    (fun r hr => radius_nets hb L hL scale r hr)
  let e : Fin k ≃ R := (Fintype.equivFin R).symm
  refine euclidean_of_scalars (C := 16*A) (by positivity) (fun i x => G (e i) x)
    (fun i => lip (e i)) ?_
  intro x y
  obtain ⟨i, hi⟩ := det x y
  obtain ⟨j, hj⟩ := e.surjective i
  exact ⟨j, by simpa only [hj] using hi⟩

theorem compact_chart_of_finite_charts
    {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [ProperSpace E]
    (C U : ℝ) (hU : 0 ≤ U)
    (localCharts : ∀ T : Finset X, ∃ f : T → E, ∀ x y : T,
      dist x y ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y) :
    ∃ f : X → E, ∀ x y : X,
      dist x y ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y := by
  classical
  by_cases ne : Nonempty X
  swap
  · exact ⟨fun _ => 0, fun x => (ne ⟨x⟩).elim⟩
  let o : X := Classical.choice ne
  let K (x : X) := Metric.closedBall (0 : E) (U * dist x o)
  letI (x : X) : CompactSpace (K x) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) (U * dist x o))
  let Z := ∀ x : X, K x
  let good (z : X × X) : Set Z := {g |
    dist z.1 z.2 ≤ C * dist (g z.1 : E) (g z.2 : E) ∧
      dist (g z.1 : E) (g z.2 : E) ≤ U * dist z.1 z.2}
  have ev (x : X) : Continuous (fun g : Z => (g x : E)) :=
    continuous_subtype_val.comp (continuous_apply x)
  have closed (z : X × X) : IsClosed (good z) := by
    have d := (ev z.1).dist (ev z.2)
    exact (isClosed_le continuous_const (continuous_const.mul d)).inter
      (isClosed_le d continuous_const)
  have finiteHit (J : Finset (X × X)) : ∃ g : Z, ∀ z ∈ J, g ∈ good z := by
    let T := insert o (J.image Prod.fst ∪ J.image Prod.snd)
    let root : T := ⟨o, Finset.mem_insert_self ..⟩
    obtain ⟨f, hf⟩ := localCharts T
    let g (x : X) : K x := if hx : x ∈ T then
      ⟨f ⟨x,hx⟩ - f root, by
        change dist (f ⟨x,hx⟩ - f root) 0 ≤ U * dist x o
        rw [dist_zero_right, ← dist_eq_norm]
        exact (hf ⟨x,hx⟩ root).2⟩
      else ⟨0, by
        change dist (0 : E) 0 ≤ U * dist x o
        rw [dist_self]
        exact mul_nonneg hU dist_nonneg⟩
    have val (x : X) (hx : x ∈ T) : (g x : E) = f ⟨x,hx⟩ - f root := by
      simp only [g, dif_pos hx]
    refine ⟨g, ?_⟩
    intro z hz
    have hx : z.1 ∈ T := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz))
    have hy : z.2 ∈ T := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz))
    have eqd : dist (g z.1 : E) (g z.2 : E) = dist (f ⟨z.1,hx⟩) (f ⟨z.2,hy⟩) := by
      rw [val _ hx, val _ hy, dist_eq_norm, dist_eq_norm]
      congr 1 <;> abel
    change dist z.1 z.2 ≤ C * dist (g z.1 : E) (g z.2 : E) ∧
      dist (g z.1 : E) (g z.2 : E) ≤ U * dist z.1 z.2
    rw [eqd]
    exact hf ⟨_,hx⟩ ⟨_,hy⟩
  have hit : ∃ g : Z, ∀ z, g ∈ good z := by
    by_contra hn
    have sub : (Set.univ : Set Z) ⊆ ⋃ z, (good z)ᶜ := by
      intro g _
      apply Set.mem_iUnion.mpr
      by_contra! h
      apply hn
      refine ⟨g, fun z => ?_⟩
      by_contra hz
      exact h z hz
    obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover
      (fun z => (good z)ᶜ) (fun z => (closed z).isOpen_compl) sub
    obtain ⟨g, hg⟩ := finiteHit J
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hJ (Set.mem_univ g))
    obtain ⟨hzJ, hbad⟩ := Set.mem_iUnion.mp hz
    exact hbad (hg z hzJ)
  obtain ⟨g, hg⟩ := hit
  exact ⟨fun x => (g x : E), fun x y => hg (x,y)⟩

theorem sparse_subset_doubling {T S : Set RealL2} {b : ℕ}
    (sub : T ⊆ S) (hb : DoublingAtMost S b) : DoublingAtMost T (b^2) := by
  classical
  intro o r hr
  let inc (x : T) : S := ⟨x.val, sub x.property⟩
  obtain ⟨N, hN, cover⟩ := partition_doubling_cover S b hb (inc o) (r/4) (by positivity) 2
  have recenter (c : S) : ∃ z : T, ∀ y : T, dist (inc y) c < r/4 → dist y z < r/2 := by
    by_cases H : ∃ z : T, dist (inc z) c < r/4
    · obtain ⟨z, hz⟩ := H
      refine ⟨z, ?_⟩
      intro y hy
      change dist (inc y) (inc z) < r/2
      have tri := dist_triangle (inc y) c (inc z)
      rw [dist_comm c (inc z)] at tri
      linarith only [tri, hy, hz]
    · exact ⟨o, fun y hy => (H ⟨y,hy⟩).elim⟩
  choose z hz using recenter
  refine ⟨N.image z, Finset.card_image_le.trans hN, ?_⟩
  intro y hy
  have e : (2:ℝ)^2*(r/4) = r := by ring
  obtain ⟨c, hc, hyc⟩ := cover (inc y) (by rw [e]; exact hy)
  exact ⟨z c, Finset.mem_image_of_mem z hc, hz c y hyc⟩

theorem sparse_uniform_embedding (b s : ℕ) :
    ∃ k : ℕ, ∀ S : Set RealL2, DoublingAtMost S b →
      (∀ x : S, ∃ B : Finset ℕ, B.card ≤ s ∧ ∀ i ∉ B, (x : RealL2) i = 0) →
      AdmitsBiLipschitzEmbedding S k := by
  classical
  obtain ⟨k, finiteCharts⟩ := flat_finite_uniform (b^2) s
  refine ⟨k, ?_⟩
  intro S hb sparse
  let C : ℝ := 16*(2*(s:ℝ)+1)
  let U := Real.sqrt (k:ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have loc (J : Finset S) : ∃ f : J → EuclideanSpace ℝ (Fin k), ∀ x y : J,
      dist x y ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y := by
    let W := J.image (fun x : S => x.val)
    let T : Set RealL2 := W
    letI : Fintype T := W.finite_toSet.fintype
    have sub : T ⊆ S := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (show v ∈ W from hv)
      exact x.property
    obtain ⟨f, hf⟩ := finiteCharts T (sparse_subset_doubling sub hb)
      (fun x => sparse ⟨x.val, sub x.property⟩)
    let inc (x : J) : T := ⟨x.val.val, Finset.mem_image_of_mem _ x.property⟩
    exact ⟨fun x => f (inc x), fun x y => hf (inc x) (inc y)⟩
  obtain ⟨f, hf⟩ := compact_chart_of_finite_charts C U hU loc
  refine ⟨f, 1/C, by positivity, max 1 (U*C), le_max_left .., ?_⟩
  intro x y
  obtain ⟨lo, hi⟩ := hf x y
  constructor
  · calc
      (1/C) * dist x y = dist x y / C := by ring
      _ ≤ _ := (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using lo)
  · have hs : U ≤ max 1 (U*C) * (1/C) := by
      rw [← mul_div_assoc, mul_one]
      exact (le_div_iff₀ hC).mpr (le_max_right ..)
    exact hi.trans (mul_le_mul_of_nonneg_right hs dist_nonneg)

end SparsePeel
```
