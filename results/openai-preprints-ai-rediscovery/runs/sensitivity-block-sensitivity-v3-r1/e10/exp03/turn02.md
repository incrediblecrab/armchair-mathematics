```lean
namespace RowTensor

def comp {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (z : I × J → Bool) : Bool :=
  f (fun i => g (fun j => z (i,j)))

noncomputable def row {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (w : Bool → ℝ) : ℝ :=
  ∑ i, if f (flip x {i}) ≠ f x then w (x i) else 0

private theorem neg_of_diff {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem one_row {I J : Type} (z : I × J → Bool) (i k : I) (j : J) :
    (fun l => flip z {(i,j)} (k,l)) =
    if k = i then flip (fun l => z (k,l)) {j} else fun l => z (k,l) := by
  classical
  funext l
  by_cases h : k = i
  · subst k
    simp [flip]
  · simp [flip, h]

theorem weighted_comp {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) (w v : Bool → ℝ)
    (bound : ∀ x, row g x w ≤ v (g x)) (z : I × J → Bool) :
    row (comp f g) z w ≤ row f (fun i => g (fun j => z (i,j))) v := by
  classical
  let Z (i : I) : J → Bool := fun j => z (i,j)
  let y (i : I) := g (Z i)
  have base : comp f g z = f y := rfl
  have after (i : I) (j : J) :
      comp f g (flip z {(i,j)}) =
      if g (flip (Z i) {j}) ≠ y i then f (flip y {i}) else f y := by
    change f (fun k => g (fun l => flip z {(i,j)} (k,l))) = _
    by_cases h : g (flip (Z i) {j}) ≠ y i
    · rw [if_pos h]
      apply congrArg f
      funext k
      rw [one_row]
      by_cases hk : k = i
      · subst k
        simpa [Z, flip] using neg_of_diff h
      · simp [hk, flip, y, Z]
    · rw [if_neg h]
      apply congrArg f
      funext k
      rw [one_row]
      by_cases hk : k = i
      · subst k
        simpa [Z] using (not_ne_iff.mp h)
      · simp [hk, y, Z]
  have entry (i : I) (j : J) :
      (if comp f g (flip z {(i,j)}) ≠ comp f g z then w (z (i,j)) else 0) =
      if f (flip y {i}) ≠ f y then
        (if g (flip (Z i) {j}) ≠ y i then w (z (i,j)) else 0) else 0 := by
    rw [after, base]
    by_cases h : g (flip (Z i) {j}) ≠ y i <;>
      by_cases k : f (flip y {i}) ≠ f y <;> simp [h, k]
  change (∑ p : I × J, if comp f g (flip z {p}) ≠ comp f g z then w (z p) else 0) ≤
    ∑ i, if f (flip y {i}) ≠ f y then v (y i) else 0
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : f (flip y {i}) ≠ f y
  · simp only [entry, if_pos h]
    exact bound (Z i)
  · simp [entry, h]

theorem alternating_bound {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (w v : Bool → ℝ) (r : ℝ)
    (hg : ∀ x, row g x w ≤ v (g x))
    (hf : ∀ y, row f y v ≤ r * w (f y)) (z : I × J → Bool) :
    row (comp f g) z w ≤ r * w (comp f g z) :=
  (weighted_comp f g w v hg z).trans (hf _)

structure Pack (I K : Type) [Fintype K] (f : (I → Bool) → Bool) where
  block : K → Finset I
  weight : K → ℝ
  nonneg : ∀ k, 0 ≤ weight k
  hit : ∀ k, f (flip (fun _ => false) (block k)) ≠ f (fun _ => false)
  cap : ∀ i, (∑ k, if i ∈ block k then weight k else 0) ≤ 1

noncomputable def tensor {I J K M : Type} [Fintype K] [Fintype M]
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    (p : Pack I K f) (q : Pack J M g) (hg : g (fun _ => false) = false) :
    Pack (I × J) (K × M) (comp f g) where
  block := fun u => (p.block u.1).product (q.block u.2)
  weight := fun u => p.weight u.1 * q.weight u.2
  nonneg := fun u => mul_nonneg (p.nonneg _) (q.nonneg _)
  hit := by
    classical
    rintro ⟨k,m⟩
    have e : (fun i => g (fun j =>
        flip (fun _ : I × J => false) ((p.block k).product (q.block m)) (i,j))) =
        flip (fun _ : I => false) (p.block k) := by
      funext i
      by_cases hi : i ∈ p.block k
      · have r : (fun j =>
            flip (fun _ : I × J => false) ((p.block k).product (q.block m)) (i,j)) =
            flip (fun _ : J => false) (q.block m) := by
          funext j
          simp [flip, hi]
        rw [r]
        have v := neg_of_diff (q.hit m)
        rw [hg] at v
        simpa [flip, hi] using v
      · simp [flip, hi, hg]
    simpa only [comp, e, hg] using
      (show f (flip (fun _ => false) (p.block k)) ≠ f (fun _ => false) from p.hit k)
  cap := by
    classical
    rintro ⟨i,j⟩
    calc
      _ = (∑ k, if i ∈ p.block k then p.weight k else 0) *
          (∑ m, if j ∈ q.block m then q.weight m else 0) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        by_cases h : i ∈ p.block k <;> by_cases h' : j ∈ q.block m <;> simp [h,h']
      _ ≤ 1 * 1 := mul_le_mul (p.cap i) (q.cap j)
        (Finset.sum_nonneg fun m _ => by
          by_cases h : j ∈ q.block m <;> simp [h, q.nonneg]) zero_le_one
      _ = 1 := one_mul _

theorem tensor_mass {I J K M : Type} [Fintype K] [Fintype M]
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    (p : Pack I K f) (q : Pack J M g) (hg : g (fun _ => false) = false) :
    (∑ u, (tensor p q hg).weight u) = (∑ k, p.weight k) * ∑ m, q.weight m := by
  change (∑ u : K × M, p.weight u.1 * q.weight u.2) = _
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]

end RowTensor
```
