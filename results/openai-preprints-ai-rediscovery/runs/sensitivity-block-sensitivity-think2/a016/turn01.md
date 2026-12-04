```lean
namespace HeavySingleton

private def point {I : Type} [DecidableEq I] (X : Finset I) : I → Bool :=
  fun j => decide (j ∈ X)

private def toggle {I : Type} [DecidableEq I] (X : Finset I) (j : I) : Finset I :=
  if j ∈ X then X.erase j else insert j X

private theorem flip_point {I : Type} [DecidableEq I] (X : Finset I) (j : I) :
    flip (point X) {j} = point (toggle X j) := by
  funext k
  by_cases e : k = j
  · subst k
    by_cases h : j ∈ X <;> simp [flip, point, toggle, h]
  · by_cases h : j ∈ X <;> simp [flip, point, toggle, h, e]

private def crossings {I : Type} [DecidableEq I] [Fintype I]
    (f : (I → Bool) → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun j => f (point (toggle X j)) ≠ f (point X)

/-- A pruning certificate for the square-load port-seed search, with the
star budget normalized to one. If `i` is an accepting singleton, every
accepting word uses `i`, a light port of price at most `1 - p i`, or a port
in one common set `G` of total squared price at most `1 - p i`.
Thus a seed of mass greater than one and coordinate loads at most `p j ^ 2`
needs light ports other than `i` of total squared price greater than
`p i * (1 - p i)`. -/
theorem light_tail_cover {I : Type} [DecidableEq I] [Fintype I]
    (f : (I → Bool) → Bool) (p : I → ℝ) (w : Bool → ℝ) (i : I)
    (hp : ∀ j, 0 ≤ p j) (hw : ∀ b, 0 < w b)
    (zero : f (fun _ => false) = false)
    (single : f (flip (fun _ => false) {i}) = true)
    (budget : ∀ x : I → Bool,
      (∑ j ∈ Finset.univ.filter (fun j => f (flip x {j}) ≠ f x),
        p j * w (x j)) ≤ w (f x)) :
    ∃ G : Finset I,
      (∀ j ∈ G, j ≠ i ∧ 1 < p i + p j) ∧
      (∑ j ∈ G, p j ^ 2) ≤ 1 - p i ∧
      ∀ B : Finset I, f (flip (fun _ => false) B) = true →
        i ∈ B ∨ ∃ j ∈ B, j ≠ i ∧ (p i + p j ≤ 1 ∨ j ∈ G) := by
  classical
  have bits (B : Finset I) : flip (fun _ => false) B = point B := by
    funext j
    by_cases h : j ∈ B <;> simp [flip, point, h]
  have emptyPoint : point (∅ : Finset I) = fun _ => false := by
    funext j
    simp [point]
  have partialCost (X D : Finset I) (hD : D ⊆ crossings f X) :
      (∑ j ∈ D, p j * w (point X j)) ≤ w (f (point X)) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => p j * w (point X j))
      hD (fun j _ _ => mul_nonneg (hp j) (hw _).le)
    apply h.trans
    simpa only [crossings, flip_point] using budget (point X)
  let U := Finset.univ.filter fun j => j ≠ i ∧ 1 < p i + p j
  have inU (j : I) : j ∈ U ↔ j ≠ i ∧ 1 < p i + p j := by simp [U]
  have outside {X : Finset I} (hX : X ⊆ U) : i ∉ X :=
    fun h => ((inU i).mp (hX h)).1 rfl
  let sheet (b : Bool) (X : Finset I) := if b then insert i X else X
  let aligned (X : Finset I) := ∀ b : Bool, f (point (sheet b X)) = b
  have base : aligned ∅ := by
    intro b
    cases b with
    | false => simpa [sheet, emptyPoint] using zero
    | true => simpa [sheet, bits] using single
  have stay (X : Finset I) (hX : X ⊆ U) (a : aligned X) (b : Bool)
      (j : I) (hj : j ∈ U) (price : w b ≤ w (point X j)) :
      f (point (sheet b (toggle X j))) = b := by
    have hi := outside hX
    obtain ⟨ji, heavy⟩ := (inU j).mp hj
    have ei : toggle (sheet b X) i = sheet (!b) X := by
      cases b <;> simp [sheet, toggle, hi]
    have ej : toggle (sheet b X) j = sheet b (toggle X j) := by
      cases b with
      | false => rfl
      | true =>
        ext k
        by_cases h : j ∈ X <;> by_cases e : k = i <;>
          simp [sheet, toggle, h, ji, e, Ne.symm ji]
    have vi : point (sheet b X) i = b := by cases b <;> simp [point, sheet, hi]
    have vj : point (sheet b X) j = point X j := by cases b <;> simp [point, sheet, ji]
    have mi : i ∈ crossings f (sheet b X) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ei, a (!b), a b]
      cases b <;> decide
    by_contra bad
    have mj : j ∈ crossings f (sheet b X) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by rwa [ej, a b]⟩
    have both : ({i, j} : Finset I) ⊆ crossings f (sheet b X) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact mi
      · simpa only [Finset.mem_singleton.mp hk] using mj
    have cap : p i * w b + p j * w (point X j) ≤ w b := by
      simpa [Ne.symm ji, vi, vj, a b] using partialCost _ _ both
    have large : w b < (p i + p j) * w b := by
      simpa using mul_lt_mul_of_pos_right heavy (hw b)
    nlinarith only [large, cap, mul_le_mul_of_nonneg_left price (hp j)]
  -- Find an aligned sheet whose entire lower face rejects and whose unused
  -- heavy additions all leave the upper accepting face.
  have findFace : ∃ X : Finset I, X ⊆ U ∧ aligned X ∧
      (∀ B ⊆ X, aligned B) ∧
      ∀ j ∈ U, j ∉ X → f (point (sheet true (insert j X))) = false := by
    by_cases order : w false ≤ w true
    · have down (Y : Finset I) (hYU : Y ⊆ U) (aY : aligned Y)
          (j : I) (hj : j ∈ Y) : aligned (Y.erase j) := by
        intro b
        have cost : w b ≤ w (point Y j) := by cases b <;> simp [point, hj, order]
        simpa [toggle, hj] using stay Y hYU aY b j (hYU hj) cost
      have inheritFace (Y : Finset I) : Y ⊆ U → aligned Y → ∀ B ⊆ Y, aligned B := by
        induction Y using Finset.strongInductionOn
        rename_i Y ih
        intro hYU aY B hBY
        by_cases h : Y ⊆ B
        · simpa only [Finset.Subset.antisymm hBY h] using aY
        obtain ⟨j, hj, hjB⟩ : ∃ j ∈ Y, j ∉ B := by
          by_contra! all
          apply h
          intro k hk
          exact all k hk
        apply ih (Y.erase j) (Finset.erase_ssubset hj)
          ((Finset.erase_subset _ _).trans hYU) (down Y hYU aY j hj) B
        intro k hk
        exact Finset.mem_erase.mpr ⟨fun e => hjB (e ▸ hk), hBY hk⟩
      let V := U.powerset.filter aligned
      have inV (Y : Finset I) : Y ∈ V ↔ Y ⊆ U ∧ aligned Y := by simp [V]
      have ne : V.Nonempty := ⟨∅, (inV ∅).mpr ⟨Finset.empty_subset _, base⟩⟩
      obtain ⟨X, hXV, maximal⟩ := Finset.exists_max_image V (fun Y => Y.card) ne
      obtain ⟨hX, aX⟩ := (inV X).mp hXV
      refine ⟨X, hX, aX, inheritFace X hX aX, ?_⟩
      intro j hj hn
      have low : f (point (sheet false (insert j X))) = false := by
        simpa [toggle, hn] using stay X hX aX false j hj (by simp [point, hn])
      by_contra bad
      have high : f (point (sheet true (insert j X))) = true := by
        cases e : f (point (sheet true (insert j X))) with
        | false => exact (bad e).elim
        | true => rfl
      have anew : aligned (insert j X) := by intro b; cases b <;> assumption
      have sub : insert j X ⊆ U := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hj
        · exact hX hk
      have h := maximal (insert j X) ((inV _).mpr ⟨sub, anew⟩)
      simp [hn] at h
    · have up (Y : Finset I) : Y ⊆ U → aligned Y := by
        induction Y using Finset.induction_on with
        | empty => exact fun _ => base
        | @insert j Y hn ih =>
          intro sub
          have hYU : Y ⊆ U := (Finset.subset_insert _ _).trans sub
          have hjU := sub (Finset.mem_insert_self j Y)
          intro b
          have cost : w b ≤ w (point Y j) := by
            cases b <;> simp [point, hn, le_of_not_ge order]
          simpa [toggle, hn] using stay Y hYU (ih hYU) b j hjU cost
      exact ⟨U, Finset.Subset.rfl, up U Finset.Subset.rfl, up,
        fun _ hj hn => (hn hj).elim⟩
  obtain ⟨X, hX, aX, lower, guards⟩ := findFace
  let G := U \ X
  let Z := insert i X
  have iz : i ∉ X := outside hX
  have fZ : f (point Z) = true := aX true
  have mi : i ∈ crossings f Z := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have lo : f (point X) = false := aX false
    simp [Z, toggle, iz, lo, aX true, show f (point (insert i X)) = true from fZ]
  have hg (j : I) (hj : j ∈ G) :
      j ∉ Z ∧ f (point (insert j Z)) = false := by
    obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hj
    have ji := ((inU j).mp hu).1
    refine ⟨by simp [Z, ji, hn], ?_⟩
    simpa [Z, sheet, Finset.insert_comm] using guards j hu hn
  have mg {j : I} (hj : j ∈ G) : j ∈ crossings f Z := by
    obtain ⟨hn, no⟩ := hg j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [toggle, hn, no, fZ]⟩
  have reverseCost (j : I) (hj : j ∈ G) : p j * w true ≤ w false := by
    obtain ⟨hn, no⟩ := hg j hj
    have m : j ∈ crossings f (insert j Z) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [toggle, hn, fZ, no]⟩
    have h := partialCost (insert j Z) {j} (Finset.singleton_subset_iff.mpr m)
    rw [no] at h
    simpa [point] using h
  have sub : insert i G ⊆ crossings f Z := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact mi
    · exact mg hj
  have notG : i ∉ G := fun h => ((inU i).mp (Finset.mem_sdiff.mp h).1).1 rfl
  have cap := partialCost Z (insert i G) sub
  rw [Finset.sum_insert notG, fZ] at cap
  have vi : point Z i = true := by simp [point, Z]
  rw [vi] at cap
  have sq : (∑ j ∈ G, p j ^ 2) * w true ≤ ∑ j ∈ G, p j * w (point Z j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have vj : point Z j = false := by simp [point, (hg j hj).1]
    rw [vj]
    calc
      p j ^ 2 * w true = p j * (p j * w true) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (reverseCost j hj) (hp j)
  refine ⟨G, fun j hj => (inU j).mp (Finset.mem_sdiff.mp hj).1, ?_, ?_⟩
  · by_contra! over
    have large := mul_lt_mul_of_pos_right over (hw true)
    nlinarith only [cap, sq, large]
  · intro B hit
    rw [bits] at hit
    by_cases hi : i ∈ B
    · exact Or.inl hi
    right
    by_contra! miss
    have bX : B ⊆ X := by
      intro j hj
      have ji : j ≠ i := fun e => hi (e ▸ hj)
      by_contra hn
      have cheapOrGuard : p i + p j ≤ 1 ∨ j ∈ G := by
        by_cases cheap : p i + p j ≤ 1
        · exact Or.inl cheap
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨(inU j).mpr ⟨ji, lt_of_not_ge cheap⟩, hn⟩)
      have forbidden : ¬ (j ≠ i ∧ (p i + p j ≤ 1 ∨ j ∈ G)) := by
        intro h
        have hm := miss j hj
        tauto
      exact forbidden ⟨ji, cheapOrGuard⟩
    have no : f (point B) = false := lower B bX false
    simp [no] at hit

end HeavySingleton
```
