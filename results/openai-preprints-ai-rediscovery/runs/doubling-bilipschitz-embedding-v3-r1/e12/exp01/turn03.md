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
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨c, hc, near⟩
      · exact cov z hz
    · have cross (c : X) (hc : c ∈ N) : max (r x) (r c) ≤ dist x c :=
        le_of_not_gt (fun h => H ⟨c, hc, h⟩)
      refine ⟨insert x N, Finset.insert_subset_insert _ hN, ?_, ?_⟩
      · intro z hz w hw hne
        rcases Finset.mem_insert.mp hz with rfl | hz
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact (hne rfl).elim
          · exact cross w hw
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · simpa only [max_comm, dist_comm] using cross z hz
          · exact sep z hz w hw hne
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨x, Finset.mem_insert_self .., by simpa using (by linarith : 0 ≤ 2*r x)⟩
        · obtain ⟨c, hc, hzc⟩ := cov z hz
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
  have heq : 2*e = r c / (Q+1) := by
    dsimp [e]
    field_simp
    <;> ring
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

end SparsePeel
```
