```lean
section BinaryResiduals

-- A squarefree tag in a product of independent two-term factors is either
-- constant or reads one free bit, possibly complemented.
def brRead {B : Type} (v : Option B) (p : Bool) (x : B → Bool) : Bool :=
  match v with
  | none => p
  | some b => if p then !(x b) else x b

theorem br_unary {B : Type} (i : B) (f : Bool → Bool) :
    ∃ (v : Option B) (p : Bool), ∀ x : B → Bool, f (x i) = brRead v p x := by
  refine ⟨if f false = f true then none else some i, f false, ?_⟩
  intro x
  cases hb : x i <;> cases h₀ : f false <;> cases h₁ : f true <;>
    simp [brRead, h₀, h₁, hb]

theorem br_squarefree_tag {B : Type} [Fintype B] (d : ℕ) (w : B → Bool → ℕ)
    (sq : ∀ x : B → Bool, d + ∑ i, w i (x i) ≤ 1) :
    ∃ (v : Option B) (p : Bool), ∀ x : B → Bool,
      decide (d + ∑ i, w i (x i) = 1) = brRead v p x := by
  classical
  let z (i : B) := if w i false ≤ w i true then true else false
  have hz (i : B) (b : Bool) : w i b ≤ w i (z i) := by
    by_cases hc : w i false ≤ w i true <;> cases b <;> simp [z, hc] <;> omega
  by_cases h : ∃ j, 0 < w j (z j)
  · obtain ⟨j, hj⟩ := h
    have htotal := sq z
    have he := Finset.sum_erase_add (Finset.univ : Finset B)
      (fun i => w i (z i)) (Finset.mem_univ j)
    have hrest : (∑ i ∈ (Finset.univ : Finset B).erase j, w i (z i)) = 0 := by omega
    have ho (i : B) (hi : i ≠ j) (b : Bool) : w i b = 0 := by
      have hle : w i (z i) ≤ ∑ k ∈ (Finset.univ : Finset B).erase j, w k (z k) :=
        Finset.single_le_sum (f := fun k => w k (z k)) (fun _ _ => Nat.zero_le _)
          (by simp [hi])
      have := hz i b
      omega
    have eqn (x : B → Bool) : (∑ i, w i (x i)) = w j (x j) :=
      Finset.sum_eq_single j (fun i _ hi => ho i hi _) (by simp)
    obtain ⟨v, p, hp⟩ := br_unary j (fun b => decide (d + w j b = 1))
    exact ⟨v, p, fun x => by rw [eqn x]; exact hp x⟩
  · have hall (i : B) (b : Bool) : w i b = 0 := by
      have hn : ¬ 0 < w i (z i) := fun hi => h ⟨i, hi⟩
      have := hz i b
      omega
    exact ⟨none, decide (d = 1), fun x => by simp [brRead, hall]⟩

-- A clause of three literals that is true for every free-bit assignment
-- must contain a constant true or two opposite literals on the same bit.
theorem br_obstruction {B : Type} (v : Fin 3 → Option B) (p : Fin 3 → Bool)
    (valid : ∀ x : B → Bool, ∃ i, brRead (v i) (p i) x = true) :
    (∃ i, v i = none ∧ p i = true) ∨
      ∃ i j b, v i = some b ∧ v j = some b ∧ p i ≠ p j := by
  classical
  by_cases pin : ∃ i, v i = none ∧ p i = true
  · exact Or.inl pin
  right
  by_contra hn
  let x (b : B) : Bool := decide (∃ j, v j = some b ∧ p j = true)
  obtain ⟨i, hh⟩ := valid x
  cases hi : v i with
  | none => exact pin ⟨i, hi, by simpa [brRead, hi] using hh⟩
  | some b =>
    cases hp : p i with
    | false =>
      have hb : x b = true := by simpa [brRead, hi, hp] using hh
      obtain ⟨j, hj, hjp⟩ : ∃ j, v j = some b ∧ p j = true := of_decide_eq_true hb
      exact hn ⟨i, j, b, hi, hj, by simp [hp, hjp]⟩
    | true =>
      have ex : ∃ j, v j = some b ∧ p j = true := ⟨i, hi, hp⟩
      have hb : x b = true := by simp [x, ex]
      simp [brRead, hi, hp, hb] at hh

def brOdd : Fin 4 → Fin 3 → Bool :=
  ![![true,false,false], ![false,true,false], ![false,false,true], ![true,true,true]]

theorem br_pin_count : ∀ i : Fin 3,
    ((Finset.univ : Finset (Fin 4)).filter fun q => brOdd q i = true).card ≤ 2 := by decide

theorem br_pair_count : ∀ i j : Fin 3,
    ((Finset.univ : Finset (Fin 4)).filter fun q => brOdd q i ≠ brOdd q j).card ≤ 2 := by decide

noncomputable def brAdmit {B : Type} (v : Fin 3 → Option B) (p : Fin 3 → Bool) :
    Finset (Fin 4) := by
  classical
  exact Finset.univ.filter fun q => ∃ x : B → Bool, ∀ i, brRead (v i) (p i) x = brOdd q i

theorem br_opposite {B : Type} (b : B) (x : B → Bool) {a c : Bool} (h : a ≠ c) :
    brRead (some b) a x ≠ brRead (some b) c x := by
  cases a <;> cases c <;> cases hb : x b <;> simp_all [brRead]

theorem br_local_bound {B : Type} (v : Fin 3 → Option B) (p : Fin 3 → Bool)
    (valid : ∀ x : B → Bool, ∃ i, brRead (v i) (p i) x = true) :
    (brAdmit v p).card ≤ 2 := by
  classical
  rcases br_obstruction v p valid with ⟨i, hi, hp⟩ | ⟨i, j, b, hi, hj, hp⟩
  · apply le_trans _ (br_pin_count i)
    apply Finset.card_le_card
    intro q hq
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hx i).symm.trans (by simp [brRead, hi, hp])⟩
  · apply le_trans _ (br_pair_count i j)
    apply Finset.card_le_card
    intro q hq
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hx i, ← hx j, hi, hj]
    exact br_opposite b x hp

-- C indexes consistent conditioned residuals. Their free bits may be
-- shared across clauses in any fashion; different residuals may overlap.
theorem br_branch_lower {C : Type} [Fintype C] {m : ℕ} (B : C → Type)
    (v : (c : C) → Fin m → Fin 3 → Option (B c)) (p : C → Fin m → Fin 3 → Bool)
    (valid : ∀ c j (x : B c → Bool), ∃ i, brRead (v c j i) (p c j i) x = true)
    (cover : ∀ y : Fin m → Fin 4, ∃ c, ∃ x : B c → Bool,
      ∀ j i, brRead (v c j i) (p c j i) x = brOdd (y j) i) :
    2^m ≤ Fintype.card C := by
  classical
  let D (c : C) (j : Fin m) := brAdmit (v c j) (p c j)
  let E := Σ c : C, (j : Fin m) → ↥(D c j)
  let proj (e : E) (j : Fin m) : Fin 4 := (e.2 j).val
  have hs : Function.Surjective proj := by
    intro y
    obtain ⟨c, x, hx⟩ := cover y
    have hy (j : Fin m) : y j ∈ D c j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx j⟩
    exact ⟨⟨c, fun j => ⟨y j, hy j⟩⟩, rfl⟩
  have bound : 4^m ≤ Fintype.card C * 2^m := calc
    4^m = Fintype.card (Fin m → Fin 4) := by simp
    _ ≤ Fintype.card E := Fintype.card_le_of_surjective proj hs
    _ = ∑ c : C, ∏ j : Fin m, (D c j).card := by
      simp [E, Fintype.card_sigma, Fintype.card_pi]
    _ ≤ ∑ _c : C, ∏ _j : Fin m, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro c _
      exact Finset.prod_le_prod' fun j _ => br_local_bound _ _ (valid c j)
    _ = Fintype.card C * 2^m := by simp
  have he : (2 : ℕ)^m * 2^m = 4^m := by rw [← mul_pow]; norm_num
  by_contra! h
  have ht := mul_lt_mul_of_pos_right h (by positivity : 0 < (2 : ℕ)^m)
  omega

end BinaryResiduals
```
