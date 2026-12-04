```lean
namespace GroundedArcSearch

open Matrix InsertionRefit

variable {V : Type} [Fintype V]
attribute [local instance] Classical.propDecidable

private theorem strict_refutes [Nonempty V] {s : V → V → Prop}
    (hs : IsOriented s) (x : V → ℤ) (hx : ∀ j, 0 < x j)
    (hg : ∀ i, 0 < ∑ j, signedNeighbor s i j * x j) : ¬ P := by
  classical
  let w (j : V) := (x j).toNat
  have hc (j : V) : (w j : ℤ) = x j := Int.toNat_of_nonneg (hx j).le
  have indicator (S : Finset V) :
      (∑ j, (if j ∈ S then (1 : ℤ) else 0) * x j) = S.sum x := by
    have hf : Finset.univ.filter (fun j => j ∈ S) = S := by ext j; simp
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hf]
  apply notP_of_weighted_gap hs w
  · intro j
    have := hc j
    have := hx j
    omega
  · intro i
    have gap := hg i
    simp only [signedNeighbor, sub_mul, Finset.sum_sub_distrib, indicator] at gap
    have hh : (((secondNeighbors s i).sum w : ℕ) : ℤ) <
        (((firstNeighbors s i).sum w : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum, hc] using sub_pos.mp gap
    exact_mod_cast hh

/-- One adjugate, computed on the old graph, can be reused for every missing
ordered pair. The old signed matrix may be singular. If the sign test passes,
the clone counts are `h * z j` and every weighted gap after insertion is `h²`. -/
theorem notP_of_grounded_arc [DecidableEq V] [Nonempty V]
    {r : V → V → Prop} (hr : IsOriented r) {u v : V}
    (hne : u ≠ v) (huv : ¬ r u v) (hvu : ¬ r v u) :
    let A : Matrix V V ℤ := fun i j => signedNeighbor r i j + 1
    let B : Matrix V V ℤ := A.det • A.adjugate
    let d := A.det * A.det
    let e : V → ℤ := fun i => if i = u then 1 else 0
    let l : V → ℤ := fun i => if r i u ∧ ¬ reached r i v then 1 else 0
    let k : V → ℤ := fun j =>
      (if j = v then (if reached r u v then 2 else 1) else 0) -
      (if r v j ∧ ¬ reached r u j then 1 else 0)
    let X := B *ᵥ (fun _ : V => (1 : ℤ))
    let a := B *ᵥ e
    let m := B *ᵥ l
    let K := fun t : V → ℤ => ∑ j, k j * t j
    let b := d + K a
    let c := K m
    let f := K X
    let g := m v - d
    let α := b * g - c * a v
    let β := c * X v - f * g
    let γ := f * a v - b * X v
    let z := fun j => α * X j + β * a j + γ * m j
    let h := d * α - ∑ j, z j
    (∀ j, 0 < h * z j) → ¬ P := by
  classical
  intro A B d e l k X a m K b c f g α β γ z h hpos
  have hAB : A * B = d • (1 : Matrix V V ℤ) := by
    dsimp only [B, d]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  have solve (t : V → ℤ) (i : V) : (A *ᵥ (B *ᵥ t)) i = d * t i := by
    rw [Matrix.mulVec_mulVec, hAB, Matrix.smul_mulVec, Matrix.one_mulVec] <;> rfl
  have lin (row : V → ℤ) :
      (∑ j, row j * z j) =
        α * (∑ j, row j * X j) + β * (∑ j, row j * a j) +
        γ * (∑ j, row j * m j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by dsimp only [z]; ring
  have az (i : V) :
      (A *ᵥ z) i = α * d + β * (d * e i) + γ * (d * l i) := by
    have hX : (A *ᵥ X) i = d := by
      simpa only [mul_one] using solve (fun _ => 1) i
    have ha : (A *ᵥ a) i = d * e i := solve e i
    have hm : (A *ᵥ m) i = d * l i := solve l i
    calc
      _ = α * (A *ᵥ X) i + β * (A *ᵥ a) i + γ * (A *ᵥ m) i := lin (A i)
      _ = _ := by rw [hX, ha, hm]
  have tail_eq : K z = -(d * β) := by
    have ht : K z = α * f + β * K a + γ * c := lin k
    have hb : K a = b - d := by dsimp only [b]; ring
    rw [ht, hb]
    dsimp only [α, β, γ]
    ring
  have head_eq : z v = d * γ := by
    dsimp only [z, α, β, γ, g]
    ring
  have entry (i j : V) :
      signedNeighbor (insertArc r u v) i j =
        A i j - 1 + e i * k j - l i * (if j = v then 1 else 0) := by
    rw [coeff_insert hr hne huv hvu i j]
    by_cases hi : i = u <;> by_cases hj : j = v <;>
      simp [A, e, k, l, hi, hj, hr.loopless u] <;> ring
  have action (t : V → ℤ) (i : V) :
      (∑ j, signedNeighbor (insertArc r u v) i j * t j) =
        (A *ᵥ t) i - (∑ j, t j) + e i * K t - l i * t v := by
    simp_rw [entry]
    simp only [sub_mul, add_mul, one_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] <;>
      simp [Matrix.mulVec, dotProduct, K, ite_mul]
  have gap (i : V) : (∑ j, signedNeighbor (insertArc r u v) i j * z j) = h := by
    rw [action, az, tail_eq, head_eq]
    dsimp only [h]
    ring
  have hs : IsOriented (insertArc r u v) := by
    constructor
    · intro i hi
      rcases hi with old | ⟨h₁, h₂⟩
      · exact hr.loopless i old
      · exact hne (h₁.symm.trans h₂)
    · intro i j hij hji
      rcases hij with old | ⟨rfl, rfl⟩
      · rcases hji with back | ⟨rfl, rfl⟩
        · exact hr.asymmetric old back
        · exact hvu old
      · rcases hji with back | ⟨he, _⟩
        · exact hvu back
        · exact hne he.symm
  have hn : h ≠ 0 := by
    intro he
    have hp := hpos u
    simp [he] at hp
  apply strict_refutes hs (fun j => h * z j) hpos
  intro i
  calc
    0 < h * h := by simpa only [pow_two] using sq_pos_of_ne_zero hn
    _ = h * (∑ j, signedNeighbor (insertArc r u v) i j * z j) := by rw [gap i]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

end GroundedArcSearch
```
