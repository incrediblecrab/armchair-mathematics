```lean
namespace RowExchange

noncomputable def exchange {R J : Type} (z : R × J → Bool) (i r : R) :
    R × J → Bool :=
  fun q => if q.1 = i then z (r, q.2)
    else if q.1 = r then z (i, q.2) else z q

noncomputable def paint {R J : Type} (z : R × J → Bool) (S : Finset R)
    (a : J → Bool) : R × J → Bool :=
  fun q => if q.1 ∈ S then a q.2 else z q

private theorem exchange_flip {R J : Type} (z : R × J → Bool) (i r : R) (c : J)
    (same : ∀ j, z (i,j) = z (r,j)) :
    exchange (flip z {(i,c)}) i r = flip z {(r,c)} := by
  classical
  funext q
  obtain ⟨k,j⟩ := q
  by_cases hki : k = i
  · subst k
    by_cases hir : i = r
    · subst r
      simp [exchange]
    · simp [exchange, flip, hir, Ne.symm hir, same]
  · by_cases hkr : k = r
    · subst k
      simp [exchange, flip, hki, same]
    · simp [exchange, flip, hki, hkr]

private theorem twins_count {R J : Type} [Fintype R] [Fintype J]
    (f : (R × J → Bool) → Bool) (t : ℕ)
    (cap : ∀ z i, (Finset.univ.filter fun r : R =>
      f (exchange z i r) ≠ f z).card ≤ t)
    (z : R × J → Bool) (S : Finset R) (i : R) (c : J)
    (twins : ∀ r ∈ S, ∀ j, z (i,j) = z (r,j))
    (cross : f (flip z {(i,c)}) ≠ f z) :
    S.card ≤ sensitivity f + t := by
  classical
  let col (r : R) : R × J := (r,c)
  let D := Finset.univ.filter fun r : R => f (flip z {col r}) ≠ f z
  let y := flip z {(i,c)}
  let H := Finset.univ.filter fun r : R => f (exchange y i r) ≠ f y
  have sub : S ⊆ D ∪ H := by
    intro r hr
    by_cases h : f (flip z {(r,c)}) = f z
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change f (exchange (flip z {(i,c)}) i r) ≠ f (flip z {(i,c)})
      rw [exchange_flip z i r c (twins r hr), h]
      exact cross.symm
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have dc : D.card ≤ sensitivity f := by
    have inj : Function.Injective col := fun _ _ h => congrArg Prod.fst h
    have incl : D.image col ⊆ Finset.univ.filter
        (fun q => f (flip z {q}) ≠ f z) := by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    calc
      D.card = (D.image col).card := (Finset.card_image_of_injective D inj).symm
      _ ≤ sensitivityAt f z := Finset.card_le_card incl
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
  calc
    S.card ≤ (D ∪ H).card := Finset.card_le_card sub
    _ ≤ D.card + H.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add dc (cap y i)

private theorem paint_column {R J : Type} [Fintype R] [Fintype J]
    (f : (R × J → Bool) → Bool) (t : ℕ)
    (cap : ∀ z i, (Finset.univ.filter fun r : R =>
      f (exchange z i r) ≠ f z).card ≤ t)
    (z : R × J → Bool) (S : Finset R) (a : J → Bool) (c : J)
    (large : 2 * (sensitivity f + t) ≤ S.card) :
    f (paint z S (flip a {c})) = f (paint z S a) := by
  classical
  let L (A : Finset R) : R × J → Bool := fun q =>
    if q.1 ∈ A then flip a {c} q.2 else paint z S a q
  have grow (A : Finset R) (hA : A ⊆ S) (i : R) (hi : i ∈ S) (hne : i ∉ A) :
      f (L (insert i A)) = f (L A) := by
    have step : flip (L A) {(i,c)} = L (insert i A) := by
      funext q
      obtain ⟨r,j⟩ := q
      by_cases h : r = i
      · subst r
        simp [L, paint, flip, hne, hi]
      · simp [L, paint, flip, h]
    have undo : flip (L (insert i A)) {(i,c)} = L A := by
      rw [← step]
      funext q
      by_cases h : q = (i,c) <;> simp [flip, h]
    by_contra cross
    have lower := twins_count f t cap (L A) (S \ A) i c (by
      intro r hr j
      obtain ⟨hrS,hrA⟩ := Finset.mem_sdiff.mp hr
      simp [L, paint, hi, hne, hrS, hrA]) (by simpa only [step] using cross)
    have upper := twins_count f t cap (L (insert i A)) (insert i A) i c (by
      intro r hr j
      simp only [L, Finset.mem_insert_self, hr, if_true]) (by
        simpa only [undo] using Ne.symm cross)
    rw [Finset.card_sdiff_of_subset hA] at lower
    simp only [Finset.card_insert_of_notMem hne] at upper
    have hle := Finset.card_le_card hA
    omega
  have allA (A : Finset R) (hA : A ⊆ S) : f (L A) = f (L ∅) := by
    induction A using Finset.induction_on with
    | empty => rfl
    | @insert i A hi ih =>
      obtain ⟨hiS,hAS⟩ := Finset.insert_subset_iff.mp hA
      exact (grow A hAS i hiS hi).trans (ih hAS)
  have hfull : L S = paint z S (flip a {c}) := by
    funext q
    by_cases h : q.1 ∈ S <;> simp [L, paint, h]
  have hzero : L ∅ = paint z S a := by
    funext q
    simp [L]
  simpa only [hfull, hzero] using allA S Finset.Subset.rfl

theorem bulk_change {R J : Type} [Fintype R] [Fintype J]
    (f : (R × J → Bool) → Bool) (t : ℕ)
    (cap : ∀ z i, (Finset.univ.filter fun r : R =>
      f (exchange z i r) ≠ f z).card ≤ t)
    (z : R × J → Bool) (S : Finset R) (a b : J → Bool)
    (large : 2 * (sensitivity f + t) ≤ S.card) :
    f (paint z S b) = f (paint z S a) := by
  classical
  have path (D : Finset J) : f (paint z S (flip a D)) = f (paint z S a) := by
    induction D using Finset.induction_on with
    | empty =>
      have e : flip a (∅ : Finset J) = a := by funext j; simp [flip]
      rw [e]
    | @insert c D hc ih =>
      have e : flip (flip a D) {c} = flip a (insert c D) := by
        funext j
        by_cases h : j = c
        · subst j; simp [flip, hc]
        · simp [flip, h]
      rw [← e]
      exact (paint_column f t cap z S (flip a D) c large).trans ih
  let D := Finset.univ.filter fun j => a j ≠ b j
  have hit : flip a D = b := by
    funext j
    cases ha : a j <;> cases hb : b j <;> simp [flip, D, ha, hb]
  simpa only [hit] using path D

/-- A sensitive whole row at a uniform input forces either a large ordinary
sensitivity or many output-changing exchanges involving a single row. -/
theorem row_jump_bound {R J : Type} [Fintype R] [Fintype J]
    (f : (R × J → Bool) → Bool) (t : ℕ)
    (cap : ∀ z i, (Finset.univ.filter fun r : R =>
      f (exchange z i r) ≠ f z).card ≤ t)
    (a b : J → Bool) (r : R)
    (jump : f (paint (fun q => a q.2) {r} b) ≠ f (fun q => a q.2)) :
    Fintype.card R ≤ 2 * (sensitivity f + t) := by
  classical
  by_contra! h
  let z₀ : R × J → Bool := fun q => a q.2
  let z₁ := paint z₀ {r} b
  let T := (Finset.univ : Finset R).erase r
  have size : T.card + 1 = Fintype.card R := by
    simpa [T] using Finset.card_erase_add_one (Finset.mem_univ r)
  have base : f (fun q : R × J => b q.2) = f z₀ := by
    have large : 2 * (sensitivity f + t) ≤ (Finset.univ : Finset R).card := by
      simpa using h.le
    simpa [paint, z₀] using bulk_change f t cap z₀ Finset.univ a b large
  have ea : paint z₁ T a = z₁ := by
    funext q
    obtain ⟨i,j⟩ := q
    by_cases e : i = r <;> simp [paint, z₁, z₀, T, e]
  have eb : paint z₁ T b = fun q => b q.2 := by
    funext q
    obtain ⟨i,j⟩ := q
    by_cases e : i = r <;> simp [paint, z₁, z₀, T, e]
  have other := bulk_change f t cap z₁ T a b (by omega)
  rw [ea, eb] at other
  exact jump (other.symm.trans base)

theorem symmetric_row_bound {R J : Type} [Fintype R] [Fintype J]
    (f : (R × J → Bool) → Bool)
    (symm : ∀ z i r, f (exchange z i r) = f z)
    (a b : J → Bool) (r : R)
    (jump : f (paint (fun q => a q.2) {r} b) ≠ f (fun q => a q.2)) :
    Fintype.card R ≤ 2 * sensitivity f := by
  classical
  simpa using row_jump_bound f 0 (by intro z i; simp [symm]) a b r jump

end RowExchange
```
