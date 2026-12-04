```lean
namespace WidthSchedule

noncomputable def paint {I J : Type} (x : I × J → Bool) (T : Finset I)
    (r : J → Bool) (z : I × J) : Bool := if z.1 ∈ T then r z.2 else x z

def Hop {I J : Type} (F : (I × J → Bool) → ℝ) (S : ℝ) : Prop :=
  ∀ (x : I × J → Bool) (a : I) (j : J) (E : Finset I),
    (∀ i ∈ E, ∀ k, x (a,k) = x (i,k)) →
    (E.card : ℝ) * |F (flip x {(a,j)}) - F x| ≤ S

theorem batch {I J : Type} (F : (I × J → Bool) → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hop : Hop F S) (q : ℕ) (x : I × J → Bool) (E T : Finset I)
    (r : J → Bool) (j : J) (rows : ∀ i ∈ E, ∀ k, x (i,k) = r k)
    (sub : T ⊆ E) (big : (q+1)*T.card ≤ E.card) :
    (q : ℝ) * |F (paint x T (flip r {j})) - F x| ≤ S := by
  classical
  let X (U : Finset I) := paint x U (flip r {j})
  let n := q * T.card
  have step (U : Finset I) (hU : U ⊆ T) (a : I) (ha : a ∈ T) (hn : a ∉ U) :
      (n : ℝ) * |F (X (insert a U)) - F (X U)| ≤ S := by
    have e : flip (X U) {(a,j)} = X (insert a U) := by
      funext ⟨b,k⟩
      by_cases h : b = a
      · subst b
        simp [X, paint, flip, hn, rows a (sub ha)]
      · simp [X, paint, flip, h]
    have localCost := hop (X U) a j (E \ U) (fun i hi k => by
      obtain ⟨hei,hni⟩ := Finset.mem_sdiff.mp hi
      simp [X, paint, hn, hni, rows a (sub ha), rows i hei])
    rw [e] at localCost
    have size : n ≤ (E \ U).card := by
      rw [Finset.card_sdiff_of_subset (hU.trans sub)]
      have hc := Finset.card_le_card hU
      have hb := big
      rw [Nat.add_mul, Nat.one_mul] at hb
      dsimp [n]
      omega
    exact (mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ (E \ U).card by exact_mod_cast size)
      (abs_nonneg _)).trans localCost
  have loop (U : Finset I) : U ⊆ T →
      (n : ℝ) * |F (X U) - F x| ≤ (U.card : ℝ) * S := by
    induction U using Finset.induction_on with
    | empty =>
      intro _
      have e : X ∅ = x := by funext z; simp [X, paint]
      simp [e]
    | @insert a U hn ih =>
      intro h
      obtain ⟨ha,hU⟩ := Finset.insert_subset_iff.mp h
      have tri := mul_le_mul_of_nonneg_left
        (abs_sub_le (F (X (insert a U))) (F (X U)) (F x)) (Nat.cast_nonneg (α := ℝ) n)
      rw [mul_add] at tri
      rw [Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [step U hU a ha hn, ih hU]
  by_cases he : T.card = 0
  · have et := Finset.card_eq_zero.mp he
    simpa [et, paint] using hS
  · have h := loop T (by rfl)
    dsimp only [n, X] at h
    rw [Nat.cast_mul] at h
    have hp : (0 : ℝ) < T.card := by exact_mod_cast Nat.pos_of_ne_zero he
    by_contra! bad
    have stricter := mul_lt_mul_of_pos_left bad hp
    nlinarith only [stricter, h]

theorem nested_completion {I J : Type} (F : (I × J → Bool) → ℝ) (S : ℝ)
    (hS : 0 ≤ S) (hop : Hop F S) (q : ℕ) (js : List J)
    (x : I × J → Bool) (E : Finset I) (a : I) (ha : a ∈ E) (r : J → Bool)
    (rows : ∀ i ∈ E, ∀ k, x (i,k) = r k) (big : (q+1)^js.length ≤ E.card) :
    (q : ℝ) * |F (paint x {a} (js.foldl (fun w j => flip w {j}) r)) - F x| ≤
      2 * (js.length : ℝ) * S := by
  classical
  induction js generalizing x E r with
  | nil =>
    have e : paint x {a} r = x := by
      funext ⟨i,k⟩
      by_cases h : i = a
      · subst i
        simp [paint, rows a ha]
      · simp [paint, h]
    simp [e]
  | cons j js ih =>
    let k := (q+1)^js.length
    have hk : 0 < k := by dsimp [k]; positivity
    have hb : (q+1)*k ≤ E.card := by
      simpa only [k, List.length_cons, pow_succ, Nat.mul_comm] using big
    have hkE : k ≤ E.card := by
      have hh := hb
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega
    have hc : k-1 ≤ (E.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨U,hU,uc⟩ : ∃ U ⊆ E.erase a, U.card = k-1 := Finset.exists_subset_card_eq hc
    have hn : a ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
    let T := insert a U
    have tc : T.card = k := by
      change (insert a U).card = k
      rw [Finset.card_insert_of_notMem hn]
      omega
    have sub : T ⊆ E :=
      Finset.insert_subset_iff.mpr ⟨ha, hU.trans (Finset.erase_subset _ _)⟩
    let r' := flip r {j}
    let v := js.foldl (fun w i => flip w {i}) r'
    let X := paint x T r'
    let y := paint x {a} v
    let Y := paint y U r'
    have front : (q : ℝ) * |F X - F x| ≤ S :=
      batch F S hS hop q x E T r j rows sub (by rwa [tc])
    have remSize : (q+1)*U.card ≤ (E.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      have hEq : k = U.card + 1 := by omega
      have hh := hb
      rw [hEq, Nat.mul_add, Nat.mul_one] at hh
      omega
    have back : (q : ℝ) * |F Y - F y| ≤ S :=
      batch F S hS hop q y (E.erase a) U r j (fun i hi z => by
        obtain ⟨hi',hiE⟩ := Finset.mem_erase.mp hi
        simpa [y, paint, hi'] using rows i hiE z) hU remSize
    have e : paint X {a} v = Y := by
      funext ⟨i,z⟩
      by_cases h : i = a
      · subst i
        simp [X, Y, y, paint, hn]
      · simp [X, Y, y, paint, T, h]
    have mid : (q : ℝ) * |F Y - F X| ≤ 2 * (js.length : ℝ) * S := by
      rw [← e]
      apply ih (x := X) (E := T) (r := r')
      · exact Finset.mem_insert_self _ _
      · intro i hi z
        simp [X, paint, hi]
      · exact tc.ge
    have tri : |F y - F x| ≤ |F y - F Y| + |F Y - F X| + |F X - F x| := by
      calc
        _ ≤ |F y - F X| + |F X - F x| := abs_sub_le _ _ _
        _ ≤ _ := add_le_add_right (abs_sub_le _ _ _) _
    rw [abs_sub_comm (F Y) (F y)] at back
    have hh := mul_le_mul_of_nonneg_left tri (Nat.cast_nonneg (α := ℝ) q)
    rw [mul_add, mul_add] at hh
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    change (q : ℝ) * |F y - F x| ≤ 2 * ((js.length : ℝ) + 1) * S
    nlinarith only [front, back, mid, hh]

end WidthSchedule
```
