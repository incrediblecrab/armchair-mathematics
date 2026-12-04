```lean
namespace PortPair

noncomputable def dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

noncomputable def word {I : Type} (A : Finset I) : I → Bool :=
  flip (fun _ => false) A

private theorem neg_eq {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

/-- Charging an edge at both ends removes the output-weight ratio. -/
theorem square_star {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (p : I → ℝ) (w : Bool → ℝ) (hp : ∀ i, 0 ≤ p i) (hw : ∀ b, 0 < w b)
    (budget : ∀ x, (∑ i ∈ dirs f x, p i * w (x i)) ≤ w (f x))
    (x : I → Bool) : (∑ i ∈ dirs f x, p i ^ 2) ≤ 1 := by
  classical
  have edge (z : I → Bool) (i : I) (hi : i ∈ dirs f z) :
      p i * w (z i) ≤ w (f z) :=
    (Finset.single_le_sum (fun j (_ : j ∈ dirs f z) =>
      mul_nonneg (hp j) (hw (z j)).le) hi).trans (budget z)
  have opposite (i : I) (hi : i ∈ dirs f x) : p i * w (f x) ≤ w (x i) := by
    by_cases same : x i = f x
    · simpa only [same] using edge x i hi
    have cross := (Finset.mem_filter.mp hi).2
    have undo : flip (flip x {i}) {i} = x := by
      funext j
      by_cases e : j = i <;> simp [flip, e]
    have back : i ∈ dirs f (flip x {i}) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [undo]; exact cross.symm⟩
    have bit : (flip x {i}) i = f x := by simpa [flip] using neg_eq same
    have color : f (flip x {i}) = x i := (neg_eq cross.symm).symm.trans (neg_eq same.symm)
    simpa only [bit, color] using edge (flip x {i}) i back
  have h : (∑ i ∈ dirs f x, p i ^ 2) * w (f x) ≤ w (f x) := by
    rw [Finset.sum_mul]
    apply le_trans _ (budget x)
    apply Finset.sum_le_sum
    intro i hi
    calc
      p i ^ 2 * w (f x) = p i * (p i * w (f x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (opposite i hi) (hp i)
  by_contra! hbig
  have more := mul_lt_mul_of_pos_right hbig (hw (f x))
  rw [one_mul] at more
  exact (not_lt_of_ge h) more

private theorem thin_pair {I K : Type} [DecidableEq I] [Fintype K]
    (A D : K → Finset I) (c : I → ℝ) (u : K → ℝ)
    (hu : ∀ k, 0 ≤ u k) (mass : 1 < ∑ k, u k)
    (ne : ∀ k, (A k).Nonempty) (sub : ∀ k, A k ⊆ D k)
    (load : ∀ i, (∑ l ∈ Finset.univ.filter (fun l => i ∈ A l), u l) ≤ c i)
    (cap : ∀ k, (∑ i ∈ D k, c i) ≤ 1) :
    ∃ k l, k ≠ l ∧ 0 < u k ∧ 0 < u l ∧ Disjoint (A k) (A l) ∧
      ((D k) ∩ A l).card + ((D l) ∩ A k).card ≤ 1 := by
  classical
  let N (k l : K) := ((D k) ∩ A l).card
  have row (k : K) : (∑ l, u l * (N k l : ℝ)) ≤ 1 := by
    calc
      _ = ∑ l, ∑ i ∈ D k, if i ∈ A l then u l else 0 := by
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.sum_filter]
        have e : (D k).filter (fun i => i ∈ A l) = (D k) ∩ A l := by
          ext i
          simp
        rw [e]
        simp [N, mul_comm]
      _ = ∑ i ∈ D k, ∑ l, if i ∈ A l then u l else 0 := Finset.sum_comm
      _ ≤ ∑ i ∈ D k, c i := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Finset.sum_filter] using load i
      _ ≤ 1 := cap k
  let v (k l : K) := u k * (u l * (N k l : ℝ))
  have total : (∑ k, ∑ l, v k l) ≤ ∑ k, u k := by
    apply Finset.sum_le_sum
    intro k _
    simpa only [v, Finset.mul_sum, mul_one] using
      mul_le_mul_of_nonneg_left (row k) (hu k)
  have rare : ∃ k l, 0 < u k ∧ 0 < u l ∧ N k l + N l k ≤ 1 := by
    by_contra bad
    have two (k l : K) : (u k * u l) * 2 ≤ v k l + v l k := by
      by_cases hk : 0 < u k
      · by_cases hl : 0 < u l
        · have n : 2 ≤ N k l + N l k := by
            by_contra! hn
            exact bad ⟨k, l, hk, hl, by omega⟩
          have r : (2 : ℝ) ≤ (N k l : ℝ) + (N l k : ℝ) := by exact_mod_cast n
          calc
            _ ≤ (u k * u l) * ((N k l : ℝ) + (N l k : ℝ)) :=
              mul_le_mul_of_nonneg_left r (mul_nonneg (hu k) (hu l))
            _ = _ := by dsimp [v]; ring
        · have e : u l = 0 := le_antisymm (le_of_not_gt hl) (hu l)
          simp [v, e]
      · have e : u k = 0 := le_antisymm (le_of_not_gt hk) (hu k)
        simp [v, e]
    have summed : (∑ k, ∑ l, (u k * u l) * 2) ≤
        ∑ k, ∑ l, (v k l + v l k) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => two k l
    have leftEq : (∑ k, ∑ l, (u k * u l) * 2) =
        ((∑ k, u k) * (∑ l, u l)) * 2 := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    have swap : (∑ k, ∑ l, v l k) = ∑ k, ∑ l, v k l := Finset.sum_comm
    rw [leftEq] at summed
    simp only [Finset.sum_add_distrib] at summed
    rw [swap] at summed
    nlinarith only [summed, total, mul_pos (sub_pos.mpr mass) (lt_trans zero_lt_one mass)]
  obtain ⟨k, l, hk, hl, hkl⟩ := rare
  have sep : Disjoint (A k) (A l) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h₁ : 0 < N k l := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨sub k hi, hj⟩⟩
    have h₂ : 0 < N l k := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨sub l hj, hi⟩⟩
    omega
  have distinct : k ≠ l := by
    rintro rfl
    obtain ⟨i, hi⟩ := ne k
    exact Finset.disjoint_left.mp sep hi hi
  exact ⟨k, l, distinct, hk, hl, sep, hkl⟩

/-- In a square-load counterexample seed, two positive-mass words shrink
to disjoint accepting rows with at most one endpoint crossing between them
in total, counting both directions. No disjointness of the seed is assumed. -/
theorem seed_requires_thin_pair {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (p : I → ℝ) (w : Bool → ℝ)
    (W : K → Finset I) (u : K → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ b, 0 < w b) (hu : ∀ k, 0 ≤ u k)
    (zero : f (fun _ => false) = false)
    (budget : ∀ x, (∑ i ∈ dirs f x, p i * w (x i)) ≤ w (f x))
    (words : ∀ k, f (word (W k)) = true)
    (load : ∀ i, (∑ k ∈ Finset.univ.filter (fun k => i ∈ W k), u k) ≤ p i ^ 2)
    (mass : 1 < ∑ k, u k) :
    ∃ (k l : K) (B C : Finset I),
      k ≠ l ∧ 0 < u k ∧ 0 < u l ∧ B ⊆ W k ∧ C ⊆ W l ∧
      f (word B) = true ∧ f (word C) = true ∧ B.Nonempty ∧ C.Nonempty ∧
      B ⊆ dirs f (word B) ∧ C ⊆ dirs f (word C) ∧ Disjoint B C ∧
      ((dirs f (word B)) ∩ C).card + ((dirs f (word C)) ∩ B).card ≤ 1 := by
  classical
  have shrink (k : K) : ∃ B ⊆ W k, f (word B) = true ∧
      B.Nonempty ∧ B ⊆ dirs f (word B) := by
    let V := (W k).powerset.filter fun Y => f (word Y) = true
    have inV (Y : Finset I) : Y ∈ V ↔ Y ⊆ W k ∧ f (word Y) = true := by simp [V]
    have nonempty : V.Nonempty := ⟨W k, (inV _).mpr ⟨Finset.Subset.rfl, words k⟩⟩
    obtain ⟨B, hb, best⟩ := Finset.exists_min_image V (fun Y => Y.card) nonempty
    obtain ⟨bw, color⟩ := (inV _).mp hb
    refine ⟨B, bw, color, ?_, ?_⟩
    · apply Finset.nonempty_iff_ne_empty.mpr
      rintro rfl
      have e : word (∅ : Finset I) = fun _ => false := by
        funext j
        simp [word, flip]
      simp [e, zero] at color
    · intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro same
      have er : flip (word B) {i} = word (B.erase i) := by
        funext j
        by_cases e : j = i
        · subst j; simp [word, flip, hi]
        · simp [word, flip, e]
      rw [er, color] at same
      have small := best (B.erase i) ((inV _).mpr ⟨(Finset.erase_subset _ _).trans bw, same⟩)
      exact (not_le_of_gt (Finset.card_lt_card (Finset.erase_ssubset hi))) small
  choose A inside color nonempty exposed using shrink
  have load' (i : I) :
      (∑ k ∈ Finset.univ.filter (fun k => i ∈ A k), u k) ≤ p i ^ 2 := by
    apply le_trans _ (load i)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inside k (Finset.mem_filter.mp hk).2⟩
    · exact fun k _ _ => hu k
  obtain ⟨k, l, diff, hk, hl, sep, few⟩ := thin_pair A (fun k => dirs f (word (A k)))
    (fun i => p i ^ 2) u hu mass nonempty exposed load'
    (fun k => square_star f p w hp hw budget (word (A k)))
  exact ⟨k, l, A k, A l, diff, hk, hl, inside k, inside l, color k, color l,
    nonempty k, nonempty l, exposed k, exposed l, sep, few⟩

end PortPair
```
