```lean
namespace CosetReciprocity

abbrev X := Fin 4
abbrev Graph := X → X → Bool

-- Unlike signedNeighbor on an oriented graph, cap counts a two-step
-- return to the source label: it reaches a point in the source orbit.
def cap (e : Graph) (i j : X) : ℤ :=
  if e i j = true then 1 else
    if ∃ k : X, e i k = true ∧ e k j = true then -1 else 0

def both (e : Graph) (i j : X) : Prop := e i j = true ∧ e j i = true

def triangle (e : Graph) : Prop :=
  ∃ a b c : X, both e a b ∧ both e b c ∧ both e c a

def star (e : Graph) (h : X) : Prop :=
  (∀ i, i ≠ h → both e h i) ∧
  (∀ i, i ≠ h → ∃ j, j ≠ h ∧ e i j = true) ∧
  ∀ j, (∑ i, if i = h then 0 else cap e i j) = if j = h then 3 else -1

instance (e : Graph) : Decidable (triangle e) := by
  unfold triangle both
  infer_instance

instance (e : Graph) (h : X) : Decidable (star e h) := by
  unfold star both
  infer_instance

def digit (z : Fin 8) (i j : X) : Bool :=
  (i != j) && z.val.testBit (if j < i then j.val else j.val - 1)

def decode (a b c d : Fin 8) (i j : X) : Bool :=
  digit (![a,b,c,d] i) i j

private theorem covers : ∀ (i : X) (a b c d : Bool), ![a,b,c,d] i = false →
    ∃ z : Fin 8, ∀ j : X, digit z i j = ![a,b,c,d] j := by
  decide

def weight (s : Fin 32) (i : X) : ℤ :=
  (if s.val.testBit i.val then 1 else 0) + (if s.val < 16 then 0 else 1)

private theorem wn (s : Fin 32) (i : X) : 0 ≤ weight s i := by
  unfold weight
  split_ifs <;> decide

def classified (e : Graph) : Prop :=
  (∃ s : Fin 32, (∃ i : X, 0 < weight s i) ∧
    ∀ j : X, (∑ i, weight s i * cap e i j) ≤ 0) ∨
  triangle e ∨ ∃ h : X, star e h

instance (e : Graph) : Decidable (classified e) := by
  unfold classified
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table : ∀ a b c d : Fin 8, classified (decode a b c d) := by
  decide

theorem shape_of_strict (e : Graph) (loopless : ∀ i, e i i = false)
    (x : X → ℤ) (hx : ∀ j, 0 ≤ x j)
    (gain : ∀ i, 0 < ∑ j, cap e i j * x j) :
    triangle e ∨ ∃ h, star e h ∧ (∑ i, if i = h then 0 else x i) < 3 * x h := by
  have row (i : X) : ∃ z : Fin 8, ∀ j, digit z i j = e i j := by
    have eq : ![e i 0,e i 1,e i 2,e i 3] = e i := by
      funext j
      fin_cases j <;> rfl
    obtain ⟨z,hz⟩ := covers i (e i 0) (e i 1) (e i 2) (e i 3)
      (by rw [eq]; exact loopless i)
    exact ⟨z, by simpa only [eq] using hz⟩
  choose z hz using row
  have he : decode (z 0) (z 1) (z 2) (z 3) = e := by
    funext i j
    have h : ![z 0,z 1,z 2,z 3] i = z i := by fin_cases i <;> rfl
    simpa only [decode, h] using hz i j
  have hc := table (z 0) (z 1) (z 2) (z 3)
  rw [he] at hc
  rcases hc with ⟨s,⟨k,hk⟩,hd⟩ | tri | ⟨h,hs⟩
  · have hp : 0 < ∑ i, weight s i * ∑ j, cap e i j * x j :=
      Finset.sum_pos' (fun i _ => mul_nonneg (wn s i) (gain i).le)
        ⟨k,Finset.mem_univ _,mul_pos hk (gain k)⟩
    simp_rw [Finset.mul_sum, ← mul_assoc] at hp
    rw [Finset.sum_comm] at hp
    simp_rw [← Finset.sum_mul] at hp
    exact False.elim (hp.not_ge (Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (hd j) (hx j)))
  · exact Or.inl tri
  · refine Or.inr ⟨h,hs,?_⟩
    let w (i : X) : ℤ := if i = h then 0 else 1
    have hw (i : X) : 0 ≤ w i := by dsimp only [w]; split <;> decide
    have other : ∀ a : X, ∃ b : X, b ≠ a := by decide
    obtain ⟨k,hk⟩ := other h
    have hp : 0 < ∑ i, w i * ∑ j, cap e i j * x j :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (gain i).le)
        ⟨k,Finset.mem_univ _,mul_pos (by simp [w,hk]) (gain k)⟩
    have col (j : X) : (∑ i, w i * cap e i j) = if j = h then 3 else -1 := by
      simpa only [w,ite_mul,zero_mul,one_mul] using hs.2.2 j
    have times (j : X) : (if j = h then (3 : ℤ) else -1) * x j =
        (if j = h then 3 * x j else 0) - (if j = h then 0 else x j) := by
      by_cases hj : j = h <;> simp [hj]
    simp_rw [Finset.mul_sum, ← mul_assoc] at hp
    rw [Finset.sum_comm] at hp
    simp_rw [← Finset.sum_mul, col, times] at hp
    rw [Finset.sum_sub_distrib] at hp
    simpa using sub_pos.mp hp

def level (A : X → X → ℕ) (d : X → ℕ) (i j : X) : Bool := decide (d i < A i j)

def amount (A T : X → X → ℕ) (i j : X) (t : ℕ) : ℤ :=
  2 * (if t < A i j then (1 : ℤ) else 0) - (if t < T i j then 1 else 0)

private theorem count_levels (B n : ℕ) (h : n ≤ B) :
    (∑ t ∈ Finset.range B, if t < n then (1 : ℤ) else 0) = n := by
  have e : (Finset.range B).filter (fun t => t < n) = Finset.range n := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun ht => ⟨ht.trans_le h,ht⟩⟩
  simp only [← Finset.sum_filter,e,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]

-- A and T are cardinalities in the group, not cardinalities divided by
-- target stabilizers. This makes step valid also for unequal orbit sizes.
theorem independent_four (A T : X → X → ℕ) (x : X → ℤ) (hx : ∀ j, 0 ≤ x j)
    (empty : ∀ i, A i i = 0) (direct : ∀ i j, A i j ≤ T i j)
    (step : ∀ i k j, 0 < A k j → A i k ≤ T i j)
    (gain : ∀ i, 0 < ∑ j, (2 * (A i j : ℤ) - T i j) * x j) :
    ∃ d : X → ℕ, (∀ i, 0 < ∑ j, amount A T i j (d i) * x j) ∧
      (triangle (level A d) ∨
        ∃ h, star (level A d) h ∧ (∑ i, if i = h then 0 else x i) < 3 * x h) := by
  classical
  have pick (i : X) : ∃ t : ℕ, 0 < ∑ j, amount A T i j t * x j := by
    let B := Finset.univ.sup (T i)
    have hb (j : X) : T i j ≤ B := Finset.le_sup (Finset.mem_univ j)
    have total : (∑ t ∈ Finset.range B, ∑ j, amount A T i j t * x j) =
        ∑ j, (2 * (A i j : ℤ) - T i j) * x j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      simp only [amount,Finset.sum_sub_distrib,← Finset.mul_sum,
        count_levels B _ ((direct i j).trans (hb j)),count_levels B _ (hb j)]
    by_contra! hn
    have hle : (∑ t ∈ Finset.range B, ∑ j, amount A T i j t * x j) ≤ 0 :=
      Finset.sum_nonpos fun t _ => hn t
    rw [total] at hle
    exact (gain i).not_ge hle
  choose d hd using pick
  refine ⟨d,hd,shape_of_strict (level A d) (fun i => by simp [level,empty i]) x hx ?_⟩
  intro i
  apply (hd i).trans_le
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (hx j)
  by_cases ha : d i < A i j
  · have ht := ha.trans_le (direct i j)
    simp [amount,cap,level,ha,ht]
  · have hn : level A d i j = false := by simp [level,ha]
    by_cases hp : ∃ k, level A d i k = true ∧ level A d k j = true
    · obtain ⟨k,h₁,h₂⟩ := hp
      have hk : d i < A i k := by simpa [level] using h₁
      have hj : d k < A k j := by simpa [level] using h₂
      have ht := hk.trans_le (step i k j ((Nat.zero_le _).trans_lt hj))
      simp [amount,cap,hn,ha,ht,hp]
    · by_cases ht : d i < T i j <;> simp [amount,cap,hn,ha,ht,hp]

end CosetReciprocity
```
