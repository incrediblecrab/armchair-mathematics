```lean
namespace SliceInfluence

noncomputable def D {I : Type} (f : (I → Bool) → Bool) (i : I) (x : I → Bool) : Bool :=
  decide (f (flip x {i}) ≠ f x)

def Degree {I : Type} : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i, Degree d (D f i)

noncomputable def supp {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    Finset (I → Bool) := Finset.univ.filter fun x => f x = true

noncomputable def active {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    Finset I := Finset.univ.filter fun i => ∃ x, D f i x = true

private theorem flip_empty' {I : Type} (x : I → Bool) : flip x ∅ = x := by
  funext k
  simp [flip]

private theorem back {I : Type} (x : I → Bool) (i : I) :
    flip (flip x {i}) {i} = x := by
  classical
  funext k
  by_cases hk : k = i <;> simp [flip, hk]

private theorem insert_flip {I : Type} [DecidableEq I] (x : I → Bool)
    (S : Finset I) (i : I) (hi : i ∉ S) :
    flip x (insert i S) = flip (flip x S) {i} := by
  funext k
  by_cases e : k = i
  · subst k
    simp [flip, hi]
  · simp [flip, e]

theorem stationary {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (S : Finset I) (miss : ∀ i ∈ S, ∀ u, f (flip u {i}) = f u) :
    f (flip x S) = f x := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [flip_empty']
  | @insert i T hi ih =>
    rw [insert_flip x T i hi, miss i (Finset.mem_insert_self _ _) _]
    exact ih fun j hj => miss j (Finset.mem_insert_of_mem hj)

theorem agree_on_active {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x y : I → Bool) (agree : ∀ i ∈ active f, x i = y i) : f y = f x := by
  classical
  let S := Finset.univ.filter fun i => x i ≠ y i
  have eq : flip x S = y := by
    funext k
    cases hx : x k <;> cases hy : y k <;> simp [S, flip, hx, hy]
  rw [← eq]
  apply stationary
  intro i hi u
  by_contra ne
  have ha : i ∈ active f := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, u, by simp [D, ne]⟩
  exact (Finset.mem_filter.mp hi).2 (agree i ha)

private theorem full_card {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (all : ∀ x, f x = true) : (supp f).card = Fintype.card (I → Bool) := by
  classical
  have e : supp f = Finset.univ := Finset.eq_univ_of_forall fun x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, all x⟩
  rw [e, Finset.card_univ]

theorem derivative_size {I : Type} [Fintype I] (f : (I → Bool) → Bool) (i : I) :
    (supp (D f i)).card ≤ 2 * (supp f).card := by
  classical
  let e : (I → Bool) ↪ (I → Bool) := ⟨fun x => flip x {i}, by
    intro x y he
    simpa only [back] using congrArg (fun u => flip u {i}) he⟩
  have sub : supp (D f i) ⊆ supp f ∪ (supp f).map e := by
    intro x hx
    have ne : f (flip x {i}) ≠ f x := by
      simpa [D] using (Finset.mem_filter.mp hx).2
    by_cases h : f x = true
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · have h' : f (flip x {i}) = true := by
        cases h1 : f x <;> cases h2 : f (flip x {i}) <;> simp_all
      exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨flip x {i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩, back x i⟩)
  have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  simpa only [Finset.card_map, two_mul] using hc

theorem minimum_weight {I : Type} [Fintype I] (d : ℕ) (f : (I → Bool) → Bool)
    (degree : Degree d f) (nz : ∃ x, f x = true) :
    Fintype.card (I → Bool) ≤ 2^d * (supp f).card := by
  classical
  induction d generalizing f with
  | zero =>
    obtain ⟨x, hx⟩ := nz
    rw [full_card f (fun y => (degree y x).trans hx)]
    simp
  | succ d ih =>
    by_cases all : ∀ x, f x = true
    · rw [full_card f all]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · have edge : ∃ i x, D f i x = true := by
        by_contra! hn
        obtain ⟨u, hu⟩ := nz
        apply all
        intro y
        have eq := agree_on_active f u y (by
          intro i hi
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
          have h := hn i x
          simp_all)
        exact eq.trans hu
      obtain ⟨i, x, hx⟩ := edge
      calc
        _ ≤ 2^d * (supp (D f i)).card := ih _ (degree i) ⟨x, hx⟩
        _ ≤ 2^d * (2 * (supp f).card) := Nat.mul_le_mul_left _ (derivative_size f i)
        _ = _ := by rw [pow_succ, Nat.mul_assoc]

private theorem indicators {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℕ) else 0) = (Finset.univ.filter p).card := by
  rw [← Finset.sum_filter]
  simp

theorem total_edges {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    (∑ i, (supp (D f i)).card) = ∑ x, sensitivityAt f x := by
  classical
  simp only [supp, sensitivityAt, ← indicators, D, decide_eq_true_eq]
  exact Finset.sum_comm

theorem active_bound {I : Type} [Fintype I] (d : ℕ) (f : (I → Bool) → Bool)
    (degree : Degree (d+1) f) : (active f).card ≤ 2^d * sensitivity f := by
  classical
  let N := Fintype.card (I → Bool)
  have pos : 0 < N := Fintype.card_pos
  have total : (∑ x, sensitivityAt f x) ≤ N * sensitivity f := by
    calc
      _ ≤ ∑ _x : I → Bool, sensitivity f := Finset.sum_le_sum fun x _ =>
        Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)
      _ = _ := by simp [N]
  have bound : (active f).card * N ≤ (2^d * sensitivity f) * N := by
    calc
      _ = ∑ _i ∈ active f, N := by simp
      _ ≤ ∑ i ∈ active f, 2^d * (supp (D f i)).card :=
        Finset.sum_le_sum fun i hi =>
          minimum_weight d _ (degree i) (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i, 2^d * (supp (D f i)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
      _ = 2^d * (∑ x, sensitivityAt f x) := by rw [← Finset.mul_sum, total_edges]
      _ ≤ 2^d * (N * sensitivity f) := Nat.mul_le_mul_left _ total
      _ = _ := by ac_rfl
  by_contra! hn
  exact (not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right hn pos)

end SliceInfluence
```
