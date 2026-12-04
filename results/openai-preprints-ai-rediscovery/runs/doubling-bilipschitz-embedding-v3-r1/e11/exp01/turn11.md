```lean
namespace DemandCuts

private def slot (a z : ℚ) : ℕ :=
  (if a ≤ z then 1 else 0) + (if a < z then 1 else 0)

private theorem slot_mono (a : ℚ) : Monotone (slot a) := by
  intro x y h
  unfold slot
  split_ifs <;> first | decide | exfalso; linarith

private theorem slot_above (a z : ℚ) : a ≤ z ↔ slot a z ≠ 0 := by
  unfold slot
  split_ifs <;> simp_all <;> linarith

private theorem slot_below (a z : ℚ) : z ≤ a ↔ slot a z ≠ 2 := by
  unfold slot
  split_ifs <;> simp_all <;> linarith

private theorem slot_eq_of_sum_eq (a : Fin 4 → ℚ) (x y : ℚ)
    (h : (∑ i, slot (a i) x) = ∑ i, slot (a i) y) :
    ∀ i, slot (a i) x = slot (a i) y := by
  have aux (v w : ℚ) (hvw : v ≤ w)
      (hs : (∑ i, slot (a i) v) = ∑ i, slot (a i) w) (i : Fin 4) :
      slot (a i) v = slot (a i) w := by
    by_contra hn
    have H := Finset.sum_lt_sum
      (s := (Finset.univ : Finset (Fin 4)))
      (fun j _ => slot_mono (a j) hvw)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (slot_mono (a i) hvw) hn⟩
    omega
  rcases le_total x y with hxy | hyx
  · exact aux x y hxy h
  · exact fun i => (aux y x hyx h.symm i).symm

private def slotRank (a : Fin 4 → ℚ) (z : ℚ) : Fin 9 :=
  ⟨∑ i, slot (a i) z, by
    have H : (∑ i, slot (a i) z) ≤ ∑ _i : Fin 4, 2 := by
      apply Finset.sum_le_sum
      intro i _
      unfold slot
      split_ifs <;> decide
    simp at H
    omega⟩

@[ext] structure RatEnd where
  side : Bool
  pos : Bool → ℚ
  rise : pos false < pos true

def RatEnd.push (f : ℚ → ℚ) (hf : StrictMono f) (v : RatEnd) : RatEnd :=
  ⟨v.side, fun i => f (v.pos i), hf v.rise⟩

abbrev OrbitCode := Bool × (Bool → Fin 9)

theorem orbit_code_card : Fintype.card OrbitCode = 162 := by
  simp [OrbitCode]

private def orbitCode (a : Fin 4 → ℚ) (v : RatEnd) : OrbitCode :=
  (v.side, fun b => slotRank a (v.pos b))

theorem endpoint_orbit_quotient
    (move : ∀ x y : (Fin 4 ⊕ Bool) → ℚ,
      (∀ i j, x i ≤ x j ↔ y i ≤ y j) →
        ∃ f : ℚ → ℚ, StrictMono f ∧ ∀ i, f (x i) = y i)
    (a : Fin 4 → ℚ) (y : RatEnd) (hy : ∀ b, ∃ i, a i = y.pos b)
    (R : RatEnd → RatEnd → Prop)
    (inv : ∀ (f : ℚ → ℚ) (hf : StrictMono f), (∀ i, f (a i) = a i) →
      ∀ v w, R v w → R (v.push f hf) (w.push f hf)) :
    ∃ typ : RatEnd → OrbitCode,
      (∀ u v w, typ u = typ v → R v w → ∃ z, R u z ∧ typ z = typ w) ∧
      ∀ z, typ z = typ y → z = y := by
  classical
  let typ := orbitCode a
  have same {u v : RatEnd} (h : typ u = typ v) (b : Bool) (i : Fin 4) :
      slot (a i) (u.pos b) = slot (a i) (v.pos b) := by
    apply slot_eq_of_sum_eq
    exact congrArg Fin.val (congrFun (congrArg Prod.snd h) b)
  refine ⟨typ, ?_, ?_⟩
  · intro u v w he hR
    let x := Sum.elim a v.pos
    let x' := Sum.elim a u.pos
    have ho (i j : Fin 4 ⊕ Bool) : x i ≤ x j ↔ x' i ≤ x' j := by
      cases i with
      | inl i =>
        cases j with
        | inl j => rfl
        | inr b =>
          change a i ≤ v.pos b ↔ a i ≤ u.pos b
          rw [slot_above, slot_above, same he b i]
      | inr b =>
        cases j with
        | inl i =>
          change v.pos b ≤ a i ↔ u.pos b ≤ a i
          rw [slot_below, slot_below, same he b i]
        | inr c =>
          change v.pos b ≤ v.pos c ↔ u.pos b ≤ u.pos c
          cases b <;> cases c <;> simp [v.rise.le, u.rise.le, v.rise.not_ge, u.rise.not_ge]
    obtain ⟨f, hf, hfit⟩ := move x x' ho
    have fix (i : Fin 4) : f (a i) = a i := hfit (.inl i)
    have hv : v.push f hf = u := by
      apply RatEnd.ext
      · exact (congrArg Prod.fst he).symm
      · funext b
        exact hfit (.inr b)
    refine ⟨w.push f hf, hv ▸ inv f hf fix v w hR, ?_⟩
    apply Prod.ext
    · rfl
    · funext b
      apply Fin.ext
      change (∑ i, slot (a i) (f (w.pos b))) = ∑ i, slot (a i) (w.pos b)
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [← fix i]
      simp [slot, hf.lt_iff_lt, hf.le_iff_le]
  · intro z hz
    apply RatEnd.ext
    · exact congrArg Prod.fst hz
    · funext b
      obtain ⟨i, hi⟩ := hy b
      have H := same hz b i
      apply le_antisymm
      · rw [← hi, slot_below, H, hi]
        simp [slot]
      · rw [← hi, slot_above, H, hi]
        simp [slot]

end DemandCuts
```
