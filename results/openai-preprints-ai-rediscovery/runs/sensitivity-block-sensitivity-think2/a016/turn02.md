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
    simp [Z, toggle, iz, lo, show f (point (insert i X)) = true from fZ]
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
  · by_contra! hbig
    have large := mul_lt_mul_of_pos_right hbig (hw true)
    nlinarith only [cap, sq, large]
  · intro B hit
    rw [bits] at hit
    by_cases hi : i ∈ B
    · exact Or.inl hi
    right
    by_contra hnone
    have bX : B ⊆ X := by
      intro j hj
      have ji : j ≠ i := fun e => hi (e ▸ hj)
      by_contra hn
      by_cases cheap : p i + p j ≤ 1
      · exact hnone ⟨j, hj, ji, Or.inl cheap⟩
      · have hu := (inU j).mpr ⟨ji, lt_of_not_ge cheap⟩
        exact hnone ⟨j, hj, ji, Or.inr (Finset.mem_sdiff.mpr ⟨hu, hn⟩)⟩
    have no : f (point B) = false := lower B bX false
    simp [no] at hit

private theorem charge_cover {I K : Type} [DecidableEq I] [Fintype K]
    (B : K → Finset I) (u : K → ℝ) (c : I → ℝ) (H : Finset I)
    (hu : ∀ k, 0 ≤ u k)
    (load : ∀ j, (∑ k ∈ Finset.univ.filter (fun k => j ∈ B k), u k) ≤ c j)
    (hit : ∀ k, ∃ j ∈ H, j ∈ B k) :
    (∑ k, u k) ≤ ∑ j ∈ H, c j := by
  classical
  calc
    (∑ k, u k) ≤ ∑ k, ∑ j ∈ H, if j ∈ B k then u k else 0 := by
      apply Finset.sum_le_sum
      intro k _
      obtain ⟨j, hj, hb⟩ := hit k
      have nn (t : I) (_ : t ∈ H) : 0 ≤ (if t ∈ B k then u k else 0) := by
        split_ifs
        · exact hu k
        · exact le_rfl
      simpa only [if_pos hb] using Finset.single_le_sum nn hj
    _ = ∑ j ∈ H, ∑ k, if j ∈ B k then u k else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ H, c j := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Finset.sum_filter] using load j

/-- In a normalized square-load counterexample seed, an accepting singleton
of price `p i` requires more than `p i * (1 - p i)` squared price on other
ports individually costing at most `1 - p i`. Words may overlap or repeat. -/
theorem seed_requires_light_mass {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (p : I → ℝ) (w : Bool → ℝ) (i : I)
    (B : K → Finset I) (u : K → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hw : ∀ b, 0 < w b) (hu : ∀ k, 0 ≤ u k)
    (zero : f (fun _ => false) = false)
    (single : f (flip (fun _ => false) {i}) = true)
    (budget : ∀ x : I → Bool,
      (∑ j ∈ Finset.univ.filter (fun j => f (flip x {j}) ≠ f x),
        p j * w (x j)) ≤ w (f x))
    (words : ∀ k, f (flip (fun _ => false) (B k)) = true)
    (load : ∀ j, (∑ k ∈ Finset.univ.filter (fun k => j ∈ B k), u k) ≤ p j ^ 2)
    (mass : 1 < ∑ k, u k) :
    p i * (1 - p i) <
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ p i + p j ≤ 1), p j ^ 2 := by
  classical
  obtain ⟨G, heavy, gcap, cover⟩ := light_tail_cover f p w i hp hw zero single budget
  let L := Finset.univ.filter fun j => j ≠ i ∧ p i + p j ≤ 1
  have inL (j : I) : j ∈ L ↔ j ≠ i ∧ p i + p j ≤ 1 := by simp [L]
  have sep : Disjoint L G := by
    apply Finset.disjoint_left.mpr
    intro j hl hg
    exact (not_lt_of_ge ((inL j).mp hl).2) (heavy j hg).2
  have ni : i ∉ L ∪ G := by
    intro hi
    rcases Finset.mem_union.mp hi with hl | hg
    · exact ((inL i).mp hl).1 rfl
    · exact (heavy i hg).1 rfl
  have hit (k : K) : ∃ j ∈ insert i (L ∪ G), j ∈ B k := by
    rcases cover (B k) (words k) with hi | ⟨j, hb, hne, side⟩
    · exact ⟨i, Finset.mem_insert_self _ _, hi⟩
    · have hj : j ∈ L ∪ G := by
        rcases side with cheap | hg
        · exact Finset.mem_union_left _ ((inL j).mpr ⟨hne, cheap⟩)
        · exact Finset.mem_union_right _ hg
      exact ⟨j, Finset.mem_insert_of_mem hj, hb⟩
  have bound := charge_cover B u (fun j => p j ^ 2) (insert i (L ∪ G)) hu load hit
  rw [Finset.sum_insert ni, Finset.sum_union sep] at bound
  change p i * (1 - p i) < ∑ j ∈ L, p j ^ 2
  nlinarith only [mass, bound, gcap]

end HeavySingleton
```
