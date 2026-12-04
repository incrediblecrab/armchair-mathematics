```lean
namespace RowExchange

noncomputable def exchange {R J : Type} (z : R × J → Bool) (i r : R) :
    R × J → Bool :=
  fun q => if q.1 = i then z (r, q.2)
    else if q.1 = r then z (i, q.2) else z q

noncomputable def paint {R J : Type} (z : R × J → Bool) (S : Finset R)
    (a : J → Bool) : R × J → Bool :=
  fun q => if q.1 ∈ S then a q.2 else z q

/-- All rows in `S` agree outside column `c`. -/
def StripeOn {R J : Type} (y : R × J → Bool) (S : Finset R) (c : J) : Prop :=
  ∃ u : J → Bool, ∀ r ∈ S, ∀ j : J, j ≠ c → y (r,j) = u j

/-- Count only output-changing swaps that move bits in a single column. -/
noncomputable def fan {R J : Type} [Fintype R] (f : (R × J → Bool) → Bool)
    (y : R × J → Bool) (i : R) (c : J) : Finset R :=
  Finset.univ.filter fun r =>
    (∀ j : J, j ≠ c → y (i,j) = y (r,j)) ∧ f (exchange y i r) ≠ f y

private theorem at_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    sensitivityAt f x ≤ sensitivity f := by
  classical
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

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
    (z : R × J → Bool) (S : Finset R) (i : R) (c : J)
    (cap : (fan f (flip z {(i,c)}) i c).card ≤ t)
    (twins : ∀ r ∈ S, ∀ j, z (i,j) = z (r,j))
    (cross : f (flip z {(i,c)}) ≠ f z) :
    S.card ≤ sensitivity f + t := by
  classical
  let col (r : R) : R × J := (r,c)
  let D := Finset.univ.filter fun r : R => f (flip z {col r}) ≠ f z
  let y := flip z {(i,c)}
  let H := fan f y i c
  have sub : S ⊆ D ∪ H := by
    intro r hr
    by_cases h : f (flip z {(r,c)}) = f z
    · apply Finset.mem_union.mpr
      right
      change r ∈ fan f y i c
      simp only [fan, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro j hj
        have h₁ : (i,j) ≠ (i,c) := fun e => hj (congrArg Prod.snd e)
        have h₂ : (r,j) ≠ (i,c) := fun e => hj (congrArg Prod.snd e)
        simpa only [y, flip, Finset.mem_singleton, if_neg h₁, if_neg h₂] using twins r hr j
      · change f (exchange (flip z {(i,c)}) i r) ≠ f (flip z {(i,c)})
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
      _ ≤ sensitivity f := at_le f z
  calc
    S.card ≤ (D ∪ H).card := Finset.card_le_card sub
    _ ≤ D.card + H.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add dc cap

private theorem paint_column {R J : Type} [Fintype R] [Fintype J]
    (f : (R × J → Bool) → Bool) (t : ℕ)
    (z : R × J → Bool) (S : Finset R) (a : J → Bool) (c : J)
    (cap : ∀ y i, StripeOn y S c → (fan f y i c).card ≤ t)
    (large : 2 * (sensitivity f + t) ≤ S.card) :
    f (paint z S (flip a {c})) = f (paint z S a) := by
  classical
  let L (A : Finset R) : R × J → Bool := fun q =>
    if q.1 ∈ A then flip a {c} q.2 else paint z S a q
  have stripe (A : Finset R) : StripeOn (L A) S c := by
    refine ⟨a, ?_⟩
    intro r hr j hj
    by_cases h : r ∈ A <;> simp [L, paint, flip, hr, h, hj]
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
    have lower := twins_count f t (L A) (S \ A) i c (by
      rw [step]
      exact cap _ _ (stripe _)) (by
      intro r hr j
      obtain ⟨hrS,hrA⟩ := Finset.mem_sdiff.mp hr
      simp [L, paint, hi, hne, hrS, hrA]) (by simpa only [step] using cross)
    have upper := twins_count f t (L (insert i A)) (insert i A) i c (by
      rw [undo]
      exact cap _ _ (stripe _)) (by
      intro r hr j
      simp only [L, Finset.mem_insert_self, hr, ite_true]) (by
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
    (z : R × J → Bool) (S : Finset R) (a b : J → Bool)
    (cap : ∀ y i c, StripeOn y S c → (fan f y i c).card ≤ t)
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
      exact (paint_column f t z S (flip a D) c (fun y i => cap y i c) large).trans ih
  let D := Finset.univ.filter fun j => a j ≠ b j
  have hit : flip a D = b := by
    funext j
    cases ha : a j <;> cases hb : b j <;> simp [flip, D, ha, hb]
  simpa only [hit] using path D

/-- A whole-row jump forces a large sensitivity or a large single-column swap
fan, already on an input where all but one row agree outside that column. -/
theorem stripe_jump_bound {R J : Type} [Fintype R] [Fintype J]
    (f : (R × J → Bool) → Bool) (t : ℕ)
    (cap : ∀ y i c, (∃ e : R, StripeOn y ((Finset.univ : Finset R).erase e) c) →
      (fan f y i c).card ≤ t)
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
    have hh := bulk_change f t z₀ Finset.univ a b (by
      intro y i c hy
      obtain ⟨u, hu⟩ := hy
      exact cap y i c ⟨r, u, fun k _ j hj => hu k (Finset.mem_univ k) j hj⟩) large
    have hall (v : J → Bool) :
        paint z₀ Finset.univ v = fun q : R × J => v q.2 := by
      funext q
      simp [paint]
    rw [hall b, hall a] at hh
    exact hh
  have ea : paint z₁ T a = z₁ := by
    funext q
    obtain ⟨i,j⟩ := q
    by_cases e : i = r <;> simp [paint, z₁, z₀, T, e]
  have eb : paint z₁ T b = fun q => b q.2 := by
    funext q
    obtain ⟨i,j⟩ := q
    by_cases e : i = r <;> simp [paint, z₁, z₀, T, e]
  have other := bulk_change f t z₁ T a b (fun y i c hy => cap y i c ⟨r, hy⟩) (by omega)
  rw [ea, eb] at other
  exact jump (other.symm.trans base)

theorem row_jump_bound {R J : Type} [Fintype R] [Fintype J]
    (f : (R × J → Bool) → Bool) (t : ℕ)
    (cap : ∀ z i, (Finset.univ.filter fun r : R =>
      f (exchange z i r) ≠ f z).card ≤ t)
    (a b : J → Bool) (r : R)
    (jump : f (paint (fun q => a q.2) {r} b) ≠ f (fun q => a q.2)) :
    Fintype.card R ≤ 2 * (sensitivity f + t) := by
  classical
  refine stripe_jump_bound f t ?_ a b r jump
  intro y i c _
  have sub : fan f y i c ⊆ Finset.univ.filter
      (fun k : R => f (exchange y i k) ≠ f y) := by
    intro k hk
    simp only [fan, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩
  exact (Finset.card_le_card sub).trans (cap y i)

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
