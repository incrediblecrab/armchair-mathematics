```lean
namespace SparsePeel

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

theorem pack_from_one_cover {X : Type*} [PseudoMetricSpace X] (A C : Finset X)
    (e : ℝ) (cover : ∀ z ∈ A, ∃ c ∈ C, dist z c < e)
    (sep : ∀ z ∈ A, ∀ w ∈ A, z ≠ w → 2*e ≤ dist z w) :
    A.card ≤ C.card := by
  classical
  have H (z : A) : ∃ c : C, dist (z : X) (c : X) < e := by
    obtain ⟨c, hc, hzc⟩ := cover z z.property
    exact ⟨⟨c, hc⟩, hzc⟩
  choose f hf using H
  have inj : Function.Injective f := by
    intro z w he
    apply Subtype.ext
    by_contra hne
    have hz := hf z
    rw [he] at hz
    have T := dist_triangle (z : X) ((f w : C) : X) (w : X)
    rw [dist_comm ((f w : C) : X) (w : X)] at T
    linarith only [hf w, hz, T, sep z z.property w w.property hne]
  simpa using Fintype.card_le_of_injective f inj

theorem adaptive_degree {X : Type*} [PseudoMetricSpace X] (N : Finset X)
    (r : X → ℝ) (Q : ℝ) (hQ : 0 ≤ Q) (M n : ℕ) (hn : 2*(Q+1)^2 ≤ (2:ℝ)^n)
    (cover : ∀ c : X, ∀ e : ℝ, 0 < e → ∃ C : Finset X, C.card ≤ M ∧
      ∀ z, dist z c < (2:ℝ)^n*e → ∃ u ∈ C, dist z u < e)
    (pos : ∀ x ∈ N, 0 < r x) (lip : ∀ x y, r x ≤ r y + dist x y)
    (sep : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → max (r x) (r y) ≤ dist x y)
    (c : X) (hc : c ∈ N) :
    (N.filter (fun z => dist c z ≤ Q * min (r c) (r z))).card ≤ M := by
  classical
  let A := N.filter (fun z => dist c z ≤ Q * min (r c) (r z))
  let e := r c / (2*(Q+1))
  have hr := pos c hc
  have hq : 0 < Q+1 := by linarith
  have he : 0 < e := div_pos hr (by positivity)
  have heq : 2*e = r c / (Q+1) := by dsimp [e]; field_simp
  have scale : Q*r c < (2:ℝ)^n * e := by
    dsimp [e]
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < 2*(Q+1))]
    nlinarith only [mul_le_mul_of_nonneg_right hn hr.le, mul_pos hq hr]
  obtain ⟨C, hC, hcov⟩ := cover c e he
  apply (pack_from_one_cover A C e ?_ ?_).trans hC
  · intro z hz
    obtain ⟨_, hz'⟩ := Finset.mem_filter.mp hz
    apply hcov
    rw [dist_comm z c]
    exact (hz'.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hQ)).trans_lt scale
  · intro z hz w hw hne
    obtain ⟨hzN, hz'⟩ := Finset.mem_filter.mp hz
    have bound := hz'.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hQ)
    have low : r c / (Q+1) ≤ r z := by
      apply (div_le_iff₀ hq).mpr
      linarith only [bound, lip c z]
    rw [heq]
    exact low.trans ((le_max_left ..).trans (sep z hzN w (Finset.mem_filter.mp hw).1 hne))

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

theorem peel_detectors {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (b : ℕ) (h : X → ℝ) (shift : ∀ x y, h x ≤ h y + dist x y)
    (cover : ∀ c : X, ∀ e : ℝ, 0 < e → ∃ C : Finset X, C.card ≤ b^14 ∧
      ∀ z, dist z c < (2:ℝ)^14*e → ∃ u ∈ C, dist z u < e) :
    ∃ G : Fin (b^14+1) → X → ℝ, (∀ t x y, |G t x - G t y| ≤ dist x y) ∧
      ∀ x y, 0 < h x / 8 → h x / 8 ≤ h y / 8 →
        8 * (h x / 8) ≤ dist x y → dist x y ≤ 32 * (h x / 8) →
        ∃ t, 2 * (h x / 8) ≤ |G t x - G t y| := by
  classical
  let r (x : X) := h x / 8
  let A := Finset.univ.filter fun x : X => 0 < r x
  have posA (x : X) : x ∈ A ↔ 0 < r x := by simp [A]
  have slow (x y : X) : 8*(r x - r y) ≤ dist x y := by
    dsimp only [r]
    linarith only [shift x y]
  obtain ⟨N, hNA, sep, cov⟩ := adaptive_net A r (fun x hx => (posA x).mp hx) slow
  let R (x y : X) := dist x y ≤ 76 * min (r x) (r y)
  have sym (x y : X) (H : R x y) : R y x := by
    change dist y x ≤ 76 * min (r y) (r x)
    rw [dist_comm y x, min_comm (r y) (r x)]
    exact H
  have degree (x : X) (hx : x ∈ N) : (N.filter (R x)).card ≤ b^14 := by
    apply adaptive_degree N r 76 (by norm_num) (b^14) 14 (by norm_num) cover
      (fun z hz => (posA z).mp (hNA hz)) _ sep x hx
    intro z w
    linarith only [slow z w, dist_nonneg (x := z) (y := w)]
  obtain ⟨f, hf⟩ := color_finite_net N (b^14) R sym degree
  refine colored_detectors N r 32 (by norm_num) slow
    (fun x hx => cov x ((posA x).mpr hx)) f ?_
  intro c hc w hw hne hcw
  apply hf c hc w hw hne
  change dist c w ≤ 76 * min (r c) (r w)
  linarith only [hcw]

end SparsePeel
```
