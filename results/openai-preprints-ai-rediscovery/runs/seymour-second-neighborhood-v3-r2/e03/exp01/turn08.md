```lean
namespace BallFive

def allB (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allB p n && p n

def anyB (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => anyB p n || p n

def countB (p : ℕ → Bool) : ℕ → BitVec 5
  | 0 => 0
  | n+1 => countB p n + (bif p n then 1 else 0)

def orientedB (e : ℕ → ℕ → Bool) (n : ℕ) : Bool :=
  allB (fun i => !e i i && allB (fun j => !(e i j && e j i)) i) n

def twoB (e : ℕ → ℕ → Bool) (n a z : ℕ) : Bool :=
  !e a z && anyB (fun u => e a u && e u z) n

def feasible (m : ℕ) (e : ℕ → ℕ → Bool) : Bool :=
  let n := 5+m
  let d := fun i => countB (e i) n
  orientedB e n && allB (fun a =>
    let h := countB (twoB e n a) n
    (5 : BitVec 5).ule (d a) && h.ult (d a) &&
      allB (fun j => !e a (5+j) || (h+5).ult (d a+d (5+j))) m) 5

theorem allB_spec (p : ℕ → Bool) (n : ℕ) :
    allB p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    simp only [allB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hn⟩ i hi
      by_cases he : i = n
      · simpa only [he] using hn
      · exact h i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem anyB_spec (p : ℕ → Bool) (n : ℕ) :
    anyB p n = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [anyB]
  | succ n ih =>
    simp only [anyB, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases he : i = n
      · exact Or.inr (he ▸ h)
      · exact Or.inl ⟨i, by omega, h⟩

theorem countB_spec (p : ℕ → Bool) (n : ℕ) (hn : n < 32) :
    (countB p n).toNat = ((Finset.range n).filter (fun i => p i = true)).card := by
  induction n with
  | zero => simp [countB]
  | succ n ih =>
    have hc : ((Finset.range n).filter (fun i => p i = true)).card ≤ n :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_range n).le
    have h₀ : ((Finset.range n).filter (fun i => p i = true)).card < 32 := by omega
    have h₁ : ((Finset.range n).filter (fun i => p i = true)).card + 1 < 32 := by omega
    have er : Finset.range (n+1) = insert n (Finset.range n) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_range]
      omega
    rw [countB, BitVec.toNat_add, ih (by omega), er]
    cases hp : p n <;>
      simp [hp, Finset.filter_insert, show 2^5 = (32 : ℕ) from rfl,
        Nat.mod_eq_of_lt h₀, Nat.mod_eq_of_lt h₁]

noncomputable def row (s : ℕ → ℕ → Prop) (n i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (s i)

noncomputable def targets (s : ℕ → ℕ → Prop) (n i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun z => ¬ s i z ∧
    ∃ u ∈ Finset.range n, s i u ∧ s u z)

theorem feasible_of_rows (m : ℕ) (hm : m ≤ 4) (s : ℕ → ℕ → Prop) (ho : IsOriented s)
    (hd : ∀ i < 5, 5 ≤ (row s (5+m) i).card)
    (hb : ∀ i < 5, (targets s (5+m) i).card < (row s (5+m) i).card)
    (hp : ∀ i < 5, ∀ j < m, s i (5+j) →
      (targets s (5+m) i).card + 5 < (row s (5+m) i).card + (row s (5+m) (5+j)).card) :
    ∃ e, feasible m e = true := by
  classical
  let n := 5+m
  have hn : n ≤ 9 := by dsimp [n]; omega
  let e (i j : ℕ) := decide (s i j)
  have rc (i : ℕ) : (row s n i).card ≤ n :=
    (Finset.card_le_card (show row s n i ⊆ Finset.range n from
      Finset.filter_subset _ _)).trans (Finset.card_range n).le
  have tc (i : ℕ) : (targets s n i).card ≤ n :=
    (Finset.card_le_card (show targets s n i ⊆ Finset.range n from
      Finset.filter_subset _ _)).trans (Finset.card_range n).le
  have d (i : ℕ) : (countB (e i) n).toNat = (row s n i).card := by
    rw [countB_spec _ _ (by omega)]
    simp [e, row]
  have t (i : ℕ) : (countB (twoB e n i) n).toNat = (targets s n i).card := by
    rw [countB_spec _ _ (by omega)]
    apply congrArg Finset.card
    ext z
    simp [twoB, anyB_spec, e, targets]
  refine ⟨e, ?_⟩
  change (orientedB e n && allB _ 5) = true
  simp only [orientedB, Bool.and_eq_true, allB_spec]
  constructor
  · intro i _
    constructor
    · simp [e, ho.loopless]
    · intro j _
      by_cases hij : s i j
      · simp [e, hij, ho.asymmetric hij]
      · simp [e, hij]
  · intro i hi
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply BitVec.ule_iff_toNat_le.mpr
      rw [d]
      exact hd i hi
    · apply BitVec.ult_iff_toNat_lt.mpr
      rw [t, d]
      exact hb i hi
    · intro j hj
      by_cases hij : s i (5+j)
      · rw [Bool.or_eq_true]
        right
        apply BitVec.ult_iff_toNat_lt.mpr
        have h₁ : (targets s n i).card + 5 < 32 := by have := tc i; omega
        have h₂ : (row s n i).card + (row s n (5+j)).card < 32 := by
          have := rc i
          have := rc (5+j)
          omega
        simpa only [BitVec.toNat_add, d, t, show (5 : BitVec 5).toNat = 5 from rfl,
          show 2^5 = (32 : ℕ) from rfl, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]
          using (show (targets s n i).card+5 <
            (row s n i).card+(row s n (5+j)).card from hp i hi j hj hij)
      · have he : e i (5+j) = false := by simp [e, hij]
        simp [he]

set_option pp.structureInstances.defaults true in
example (x : BitVec 4) : x + x = x <<< 1 := by
  bv_decide (config := by
    trace_state
    show_term exact {})

set_option maxHeartbeats 0 in
theorem no_feasible (m : ℕ) (hm : m ≤ 4) (e : ℕ → ℕ → Bool) : feasible m e = false := by
  interval_cases m <;>
    simp only [feasible, orientedB, twoB, allB, anyB, countB, Nat.reduceAdd] <;>
    bv_decide (config := { timeout := 300, kernel := true })

end BallFive
```
