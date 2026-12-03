```lean
namespace BidirectionalForcing

variable {V : Type} [Fintype V] [DecidableEq V]

def row (M : V → V → ℚ) (x : V → ℚ) (i : V) : ℚ := ∑ j, M i j * x j
def col (M : V → V → ℚ) (y : V → ℚ) (j : V) : ℚ := ∑ i, y i * M i j

private theorem multiply_slack (M B : V → V → ℚ) (x t : V → ℚ) (m : ℚ)
    (balance : ∀ i, row M x i = 1)
    (inv : ∀ i j, (∑ k, M i k * B k j) = if i = j then 1 else 0)
    (i j : V) :
    row M (fun k => m * x k * t j - B k j) i =
      m * t j - (if i = j then 1 else 0) := by
  calc
    _ = m * t j * row M x i - ∑ k, M i k * B k j := by
      simp only [row, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [balance, mul_one, inv]

-- A single globally maximizing cell supplies a forward forcing contact
-- and a reverse forcing contact, even without a reciprocal forward pair.
theorem exists_contact [Nonempty V] (M B : V → V → ℚ) (x t : V → ℚ)
    (hB : ∀ i j, 0 ≤ B i j) (hx : ∀ i, 0 < x i) (ht : ∀ i, 0 < t i)
    (hMx : ∀ i, row M x i = 1) (htM : ∀ i, col M t i = 1)
    (hMB : ∀ i j, (∑ k, M i k * B k j) = if i = j then 1 else 0)
    (hBM : ∀ i j, (∑ k, B i k * M k j) = if i = j then 1 else 0) :
    ∃ (d v : V) (m : ℚ) (K : V → V → ℚ), 0 < m ∧ K d v = 0 ∧
      (∀ i j, K i j = m * x i * t j - B i j) ∧ (∀ i j, 0 ≤ K i j) ∧
      (∀ i j, row M (fun k => K k j) i = m * t j - (if i = j then 1 else 0)) ∧
      (∀ i j, col M (K i) j = m * x i - (if i = j then 1 else 0)) := by
  classical
  let f (z : V × V) := B z.1 z.2 / (x z.1 * t z.2)
  obtain ⟨⟨d,v⟩, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let m := f (d,v)
  have bound (i j : V) : B i j ≤ m * (x i * t j) :=
    (div_le_iff₀ (mul_pos (hx i) (ht j))).mp (hm (i,j) (Finset.mem_univ _))
  have pos : 0 < m := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < B j v := by
      by_contra! h
      have hz (j : V) : B j v = 0 := le_antisymm (h j) (hB j v)
      have hh := hMB v v
      simp [hz] at hh
    exact (div_pos hj (mul_pos (hx j) (ht v))).trans_le (hm (j,v) (Finset.mem_univ _))
  let K (i j : V) := m * x i * t j - B i j
  refine ⟨d,v,m,K,pos,?_,fun _ _ => rfl,?_,multiply_slack M B x t m hMx hMB,?_⟩
  · have he : m * (x d * t v) = B d v :=
      div_mul_cancel₀ _ (mul_pos (hx d) (ht v)).ne'
    dsimp only [K]
    rw [mul_assoc, he, sub_self]
  · intro i j
    exact sub_nonneg.mpr (by simpa only [mul_assoc] using bound i j)
  · intro i j
    have H := multiply_slack (fun a b => M b a) (fun a b => B b a) t x m
      (fun a => by simpa only [row, col, mul_comm] using htM a)
      (fun a b => by simpa only [mul_comm, eq_comm] using hBM b a) j i
    simpa only [row, col, K, mul_comm, mul_left_comm, mul_assoc, eq_comm] using H

private theorem pair (M : V → V → ℚ) (y k : V → ℚ) (v : V) (h : ℚ)
    (identity : ∀ i, row M k i = h - (if i = v then 1 else 0)) :
    (∑ j, col M y j * k j) = h * (∑ i, y i) - y v := by
  calc
    _ = ∑ i, y i * row M k i := by
      simp only [row, col, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by
      simp only [identity, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp [mul_comm]

theorem single_share (M : V → V → ℚ) (y k : V → ℚ) (d v : V) (h : ℚ)
    (identity : ∀ i, row M k i = h - (if i = v then 1 else 0))
    (hk : ∀ j, 0 ≤ k j) (hd : k d = 0)
    (off : ∀ j, j ≠ d → col M y j ≤ 0) :
    h * (∑ i, y i) ≤ y v := by
  apply sub_nonpos.mp
  rw [← pair M y k v h identity]
  exact Finset.sum_nonpos fun j _ => by
    by_cases hj : j = d
    · simp [hj, hd]
    · exact mul_nonpos_of_nonpos_of_nonneg (off j hj) (hk j)

-- The first cost counts one unit for a missing in-arc to v and two
-- for an exact second neighbor. The other cost uses full residuals,
-- so includes second neighbors restored through either deleted vertex.
theorem common_exact (M : V → V → ℚ) (y k : V → ℚ) (d v : V) (h : ℚ)
    (identity : ∀ i, row M k i = h - (if i = v then 1 else 0))
    (yv : y v = 0) (hd : k d = 0) (hk : ∀ j, 0 ≤ k j)
    (off : ∀ j, j ≠ d → j ≠ v → col M y j ≤ 0) :
    (k v - h) * (∑ i, y i) =
      k v * (∑ i, y i * (1 - M i v)) +
        ∑ j ∈ Finset.univ.erase v, -(col M y j) * k j ∧
    0 ≤ ∑ j ∈ Finset.univ.erase v, -(col M y j) * k j := by
  have hp := pair M y k v h identity
  rw [yv, sub_zero] at hp
  have hs := Finset.sum_erase_add (s := Finset.univ)
    (fun j => col M y j * k j) (Finset.mem_univ v)
  have hc : (∑ i, y i * (1 - M i v)) = (∑ i, y i) - col M y v := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, col]
  constructor
  · rw [hc]
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith only [hs, hp, mul_comm (k v) (col M y v),
      sub_mul (k v) h (∑ i, y i), mul_sub (k v) (∑ i, y i) (col M y v)]
  · apply Finset.sum_nonneg
    intro j hj
    by_cases h' : j = d
    · simp [h', hd]
    · exact mul_nonneg (neg_nonneg.mpr (off j h' (Finset.mem_erase.mp hj).1)) (hk j)

theorem common_floor (M : V → V → ℚ) (y k : V → ℚ) (d v : V) (h : ℚ)
    (identity : ∀ i, row M k i = h - (if i = v then 1 else 0))
    (yv : y v = 0) (hd : k d = 0) (hk : ∀ j, 0 ≤ k j)
    (off : ∀ j, j ≠ d → j ≠ v → col M y j ≤ 0)
    (hy : ∀ i, 0 ≤ y i) (mass : 0 < ∑ i, y i) (cap : ∀ i, M i v ≤ 1) :
    h ≤ k v ∧ (0 < h → k v = h → ∀ i, 0 < y i → M i v = 1) := by
  obtain ⟨he, hn⟩ := common_exact M y k d v h identity yv hd hk off
  have term (i : V) : 0 ≤ y i * (1 - M i v) :=
    mul_nonneg (hy i) (sub_nonneg.mpr (cap i))
  have cost := Finset.sum_nonneg (s := Finset.univ) (fun i _ => term i)
  constructor
  · by_contra! H
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr H) mass).not_ge
      (he ▸ add_nonneg (mul_nonneg (hk v) cost) hn)
  · intro hh eqv i hi
    have hle := Finset.single_le_sum (f := fun i => y i * (1 - M i v))
      (s := Finset.univ) (fun i _ => term i) (Finset.mem_univ i)
    by_contra neq
    have hp := (mul_pos hi (sub_pos.mpr (lt_of_le_of_ne (cap i) neq))).trans_le hle
    rw [eqv, sub_self, zero_mul] at he
    linarith only [mul_pos hh hp, hn, he]

end BidirectionalForcing
```
