```lean
open scoped BigOperators

private theorem fc31_tight {I : Type*} [Fintype I] (g h : I → ℕ)
    (hle : ∀ i, g i ≤ h i) (hback : (∑ i, h i) ≤ ∑ i, g i)
    (i : I) : g i = h i := by
  classical
  by_contra hn
  have ht : (∑ j, g j) < ∑ j, h j :=
    Finset.sum_lt_sum (fun j _ => hle j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) hn⟩
  omega

theorem fc31_cover_saturation {X : Type*} [Fintype X]
    (a : Fin 31 → X → ℕ)
    (hcap : ∀ x, (∑ i, a i x) ≤ 4)
    (hw : ∀ i, Fintype.card X ≤ 8 * ∑ x, a i x)
    (hp : Fintype.card X ≤ 8 * ∑ x, ((∑ i, a i x) % 2)) :
    (∀ i, 8 * (∑ x, a i x) = Fintype.card X) ∧
    (8 * (∑ x, ((∑ i, a i x) % 2)) = Fintype.card X) ∧
    ∀ x, (∑ i, a i x) + (∑ i, a i x) % 2 = 4 := by
  classical
  let d (x : X) := ∑ i, a i x
  let w (i : Fin 31) := 8 * ∑ x, a i x
  have hswap : (∑ i, w i) = 8 * ∑ x, d x := by
    change (∑ i, 8 * ∑ x, a i x) = 8 * ∑ x, ∑ i, a i x
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hlo : 31 * Fintype.card X ≤ ∑ i, w i := by
    calc
      _ = ∑ _ : Fin 31, Fintype.card X := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hw i
  have hpt (x : X) : d x + d x % 2 ≤ 4 := by
    have hh : d x ≤ 4 := hcap x
    omega
  have htotal : (∑ x, d x) + (∑ x, d x % 2) ≤ Fintype.card X * 4 := by
    calc
      _ = ∑ x, (d x + d x % 2) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _ : X, (4 : ℕ) := Finset.sum_le_sum fun x _ => hpt x
      _ = _ := by simp [nsmul_eq_mul]
  change Fintype.card X ≤ 8 * ∑ x, d x % 2 at hp
  have hb : (∑ i, w i) ≤ 31 * Fintype.card X := by omega
  have he : Fintype.card X * 4 ≤ (∑ x, d x) + ∑ x, d x % 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (fc31_tight (fun _ : Fin 31 => Fintype.card X) w hw
      (by simpa [nsmul_eq_mul] using hb) i).symm
  · change 8 * (∑ x, d x % 2) = Fintype.card X
    omega
  · intro x
    exact fc31_tight (fun z => d z + d z % 2) (fun _ : X => 4) hpt
      (by simpa [Finset.sum_add_distrib, nsmul_eq_mul] using he) x

/-
The remote directions give a contradiction without enumerating flats. Join i,j
when D_i D_j f is nonzero. At an i-crossing, every neighbor of i crosses
at exactly one of its two endpoints: leaving the derivative flat toggles
D_i f, and derivatives commute. Thus each degree is at most 2(4-1)=6.

Choose i and three independent columns of its rank-three flat system. These
four coordinates Q contain three graph edges, so at most 4*6-2*3=18
outside coordinates neighbor Q. At least nine are remote. Their derivatives
are invariant under changing Q. For every fixed outside assignment, use the
three basis columns to reach an i-crossing. The two endpoints have five
Q-crossings between them (i twice and each basis direction once), so one
has at least three. Hence the remote count is at most one everywhere,
incompatible with nine derivative supports of density 1/8.
-/
theorem fc31_remote_obstruction {R X : Type*} [Fintype R] [Fintype X]
    [Nonempty X] (a : R → X → ℕ) (hR : 9 ≤ Fintype.card R)
    (hw : ∀ r, Fintype.card X ≤ 8 * ∑ x, a r x)
    (hremote : ∀ x, (∑ r, a r x) ≤ 1) : False := by
  classical
  have hs : Fintype.card R * Fintype.card X ≤ 8 * ∑ x, ∑ r, a r x := by
    calc
      _ = ∑ _ : R, Fintype.card X := by simp [nsmul_eq_mul]
      _ ≤ ∑ r, 8 * ∑ x, a r x := Finset.sum_le_sum fun r _ => hw r
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  have hu : (∑ x, ∑ r, a r x) ≤ Fintype.card X := by
    calc
      _ ≤ ∑ _ : X, (1 : ℕ) := Finset.sum_le_sum fun x _ => hremote x
      _ = _ := by simp
  have hm := Nat.mul_le_mul_right (Fintype.card X) hR
  have hpos : 0 < Fintype.card X := Fintype.card_pos
  omega
```
