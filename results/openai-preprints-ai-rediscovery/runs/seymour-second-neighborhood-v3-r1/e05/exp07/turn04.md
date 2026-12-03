```lean
namespace DeletionCirculation

open _root_.Problem.Problem

def cut {V : Type} (r : V → V → Prop) (d a b : V) : Prop :=
  a ≠ d ∧ b ≠ d ∧ r a b

noncomputable def privateSet {V : Type} [Fintype V] (r : V → V → Prop) (d i : V) :
    Finset V := by
  classical
  exact (secondNeighbors r i).filter (fun j => j ≠ d ∧ j ∉ secondNeighbors (cut r d) i)

variable {V : Type} [Fintype V] {r : V → V → Prop} {d i j : V}

theorem mem_first : j ∈ firstNeighbors r i ↔ r i j := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem mem_second : j ∈ secondNeighbors r i ↔
    j ≠ i ∧ ¬ r i j ∧ ∃ a, r i a ∧ r a j := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem mem_private : j ∈ privateSet r d i ↔
    j ∈ secondNeighbors r i ∧ j ≠ d ∧ j ∉ secondNeighbors (cut r d) i := by
  classical
  exact Finset.mem_filter

theorem private_iff (hi : i ≠ d) :
    j ∈ privateSet r d i ↔ j ∈ secondNeighbors r i ∧ j ≠ d ∧
      ∀ a, r i a → r a j → a = d := by
  rw [mem_private]
  constructor
  · rintro ⟨hs, hj, hn⟩
    obtain ⟨hji, hij, _⟩ := mem_second.mp hs
    refine ⟨hs, hj, fun a hia haj => ?_⟩
    by_contra ha
    exact hn (mem_second.mpr
      ⟨hji, fun h => hij h.2.2, a, ⟨hi, ha, hia⟩, ha, hj, haj⟩)
  · rintro ⟨hs, hj, hall⟩
    refine ⟨hs, hj, fun hc => ?_⟩
    obtain ⟨_, _, a, hia, haj⟩ := mem_second.mp hc
    exact hia.2.1 (hall a hia.2.2 haj.2.2)

theorem private_arcs (hi : i ≠ d) (hp : j ∈ privateSet r d i) :
    r i d ∧ r d j := by
  obtain ⟨hs, _, hall⟩ := (private_iff hi).mp hp
  obtain ⟨_, _, a, hia, haj⟩ := mem_second.mp hs
  obtain rfl := hall a hia haj
  exact ⟨hia, haj⟩

theorem cut_second_sub (h : j ∈ secondNeighbors (cut r d) i) :
    j ∈ secondNeighbors r i := by
  obtain ⟨hji, hn, a, hia, haj⟩ := mem_second.mp h
  exact mem_second.mpr ⟨hji, fun hij => hn ⟨hia.1, haj.2.1, hij⟩,
    a, hia.2.2, haj.2.2⟩

noncomputable def ind (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

theorem signed_eq (r : V → V → Prop) (i j : V) :
    (signedNeighbor r i j : ℚ) = ind (r i j) - ind (j ∈ secondNeighbors r i) := by
  classical
  by_cases hf : r i j <;> by_cases hs : j ∈ secondNeighbors r i <;>
    simp [signedNeighbor, mem_first, ind, hf, hs]

theorem entry (hi : i ≠ d) (j : V) :
    (signedNeighbor r i j : ℚ) = (signedNeighbor (cut r d) i j : ℚ) +
      ind (j = d) * (signedNeighbor r i d : ℚ) - ind (j ∈ privateSet r d i) := by
  classical
  by_cases hj : j = d
  · subst j
    have hc : (signedNeighbor (cut r d) i d : ℚ) = 0 := by
      simp [signed_eq, ind, mem_second, cut]
    simp [hc, ind, mem_private]
  · have hf : cut r d i j ↔ r i j := by simp [cut, hi, hj]
    by_cases ht : j ∈ secondNeighbors (cut r d) i
    · have hs := cut_second_sub ht
      simp [signed_eq, ind, hf, hj, mem_private, hs, ht]
    · by_cases hs : j ∈ secondNeighbors r i <;>
        simp [signed_eq, ind, hf, hj, mem_private, hs, ht]

noncomputable def gap (r : V → V → Prop) (w : V → ℚ) (i : V) : ℚ :=
  ∑ j, (signedNeighbor r i j : ℚ) * w j

theorem row_identity (hi : i ≠ d) (w : V → ℚ) :
    gap r w i = gap (cut r d) w i + signedNeighbor r i d * w d -
      (privateSet r d i).sum w := by
  classical
  have he (j : V) : (signedNeighbor r i j : ℚ) * w j =
      (signedNeighbor (cut r d) i j : ℚ) * w j +
      (if j = d then (signedNeighbor r i d : ℚ) * w j else 0) -
      (if j ∈ privateSet r d i then w j else 0) := by
    conv_lhs => rw [entry hi j]
    unfold ind
    split_ifs <;> ring
  have hs : (∑ j : V, if j ∈ privateSet r d i then w j else 0) =
      (privateSet r d i).sum w := by
    rw [← Finset.sum_filter]
    have e : Finset.univ.filter (fun j : V => j ∈ privateSet r d i) = privateSet r d i := by
      ext j
      simp
    rw [e]
  unfold gap
  calc
    _ = _ := Finset.sum_congr rfl (fun j _ => he j)
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]; simp

theorem arc_budget (h : cut r d i j) :
    ind (r j d) - ind (d ∈ secondNeighbors r i) ≤ ind (r i d ∧ r j d) := by
  classical
  by_cases hj : r j d
  · by_cases hi : r i d
    · by_cases hs : d ∈ secondNeighbors r i <;> simp [ind, hi, hj, hs]
    · have hs : d ∈ secondNeighbors r i :=
        mem_second.mpr ⟨Ne.symm h.1, hi, j, h.2.2, hj⟩
      simp [ind, hi, hj, hs]
  · by_cases hs : d ∈ secondNeighbors r i <;> simp [ind, hj, hs]

structure Data (r : V → V → Prop) (d : V) (f : V → V → ℚ) (y : V → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ f i j
  support : ∀ i j, ¬ cut r d i j → f i j = 0
  outgoing : ∀ i, ∑ j, f i j = y i
  incoming : ∀ j, ∑ i, f i j = y j
  dual : ∀ j, (∑ i, y i * (signedNeighbor (cut r d) i j : ℚ)) ≤ 0

noncomputable def internal (r : V → V → Prop) (d : V) (f : V → V → ℚ) : ℚ :=
  ∑ i, ∑ j, f i j * ind (r i d ∧ r j d)

variable {f : V → V → ℚ} {y w : V → ℚ}

theorem column_budget (c : Data r d f y) :
    (∑ i, y i * (signedNeighbor r i d : ℚ)) ≤ internal r d f := by
  classical
  let a := fun i : V => ind (r i d)
  let b := fun i : V => ind (d ∈ secondNeighbors r i)
  have ha : (∑ i, ∑ j, f i j * a j) = ∑ j, y j * a j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, c.incoming]
  have hb : (∑ i, ∑ j, f i j * b i) = ∑ i, y i * b i := by
    simp_rw [← Finset.sum_mul, c.outgoing]
  calc
    _ = ∑ i, y i * (a i - b i) := by simp only [signed_eq, a, b]
    _ = ∑ i, ∑ j, f i j * (a j - b i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ha, hb]
    _ ≤ _ := by
      unfold internal
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      by_cases h : cut r d i j
      · exact mul_le_mul_of_nonneg_left (arc_budget h) (c.nonneg i j)
      · simp [c.support i j h]

theorem budget (c : Data r d f y) (hw : ∀ j, 0 ≤ w j) :
    (∑ i, y i * gap r w i) ≤ w d * internal r d f -
      ∑ i, y i * (privateSet r d i).sum w := by
  classical
  have hz : y d = 0 := by
    rw [← c.outgoing d]
    exact Finset.sum_eq_zero (fun j _ => c.support d j (fun h => h.1 rfl))
  have hc : (∑ i, y i * gap (cut r d) w i) ≤ 0 := by
    calc
      _ = ∑ j, (∑ i, y i * (signedNeighbor (cut r d) i j : ℚ)) * w j := by
        simp only [gap, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ ≤ 0 := Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (c.dual j) (hw j))
  have he (i : V) : y i * gap r w i =
      y i * gap (cut r d) w i + y i * (signedNeighbor r i d : ℚ) * w d -
      y i * (privateSet r d i).sum w := by
    by_cases h : i = d
    · subst i; simp [hz]
    · rw [row_identity h w]; ring
  calc
    _ = (∑ i, y i * gap (cut r d) w i) +
        (∑ i, y i * (signedNeighbor r i d : ℚ)) * w d -
        ∑ i, y i * (privateSet r d i).sum w := by
      simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (column_budget c) (hw d)]

theorem clean_bypass_of_surplus (c : Data r d f y) (hw : ∀ j, 0 ≤ w j)
    (hmin : ∀ j, w d ≤ w j) (hpos : 0 < ∑ i, y i * gap r w i) :
    ∃ i k, 0 < f i k ∧ cut r d i k ∧ r i d ∧ r k d ∧ privateSet r d i = ∅ := by
  classical
  by_contra hn
  have cost (i j : V) : w d * (f i j * ind (r i d ∧ r j d)) ≤
      f i j * (privateSet r d i).sum w := by
    have hz : 0 ≤ (privateSet r d i).sum w := Finset.sum_nonneg (fun k _ => hw k)
    by_cases hij : r i d ∧ r j d
    · by_cases hf : 0 < f i j
      · have ha : cut r d i j := by
          by_contra h
          exact hf.ne' (c.support i j h)
        have hne : (privateSet r d i).Nonempty := Finset.nonempty_iff_ne_empty.mpr
          (fun he => hn ⟨i, j, hf, ha, hij.1, hij.2, he⟩)
        obtain ⟨u, hu⟩ := hne
        have hle : w d ≤ (privateSet r d i).sum w :=
          (hmin u).trans (Finset.single_le_sum (f := w) (fun k _ => hw k) hu)
        simpa [ind, hij, mul_comm (w d)] using mul_le_mul_of_nonneg_left hle (c.nonneg i j)
      · have hzero := le_antisymm (le_of_not_gt hf) (c.nonneg i j)
        simp [hzero]
    · simp [ind, hij, mul_nonneg (c.nonneg i j) hz]
  have hbound : w d * internal r d f ≤ ∑ i, y i * (privateSet r d i).sum w := by
    calc
      _ = ∑ i, ∑ j, w d * (f i j * ind (r i d ∧ r j d)) := by
        simp only [internal, Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, f i j * (privateSet r d i).sum w :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => cost i j))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, c.outgoing]
  linarith [budget c hw]

theorem clean_bypass (c : Data r d f y) (hw : ∀ j, 0 ≤ w j)
    (hmin : ∀ j, w d ≤ w j) (hy : ∃ i, 0 < y i) (hg : ∀ i, 0 < gap r w i) :
    ∃ i k, 0 < f i k ∧ cut r d i k ∧ r i d ∧ r k d ∧ privateSet r d i = ∅ := by
  classical
  have hnny (i : V) : 0 ≤ y i := by
    rw [← c.outgoing i]
    exact Finset.sum_nonneg (fun j _ => c.nonneg i j)
  obtain ⟨v, hv⟩ := hy
  exact clean_bypass_of_surplus c hw hmin
    (Finset.sum_pos' (fun i _ => mul_nonneg (hnny i) (hg i).le)
      ⟨v, Finset.mem_univ _, mul_pos hv (hg v)⟩)

end DeletionCirculation
```
