```lean
namespace NeutralArcSearch

open InsertionRefit

variable {V : Type} [Fintype V]
attribute [local instance] Classical.propDecidable

noncomputable def score (r : V → V → Prop) (w : V → ℤ) (i : V) : ℤ :=
  ∑ j, signedNeighbor r i j * w j

private theorem score_mix (r : V → V → Prop) (i : V) (s t : ℤ) (a b : V → ℤ) :
    score r (fun j => s * a j + t * b j) i =
      s * score r a i + t * score r b i := by
  unfold score
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem refutes [Nonempty V] {r : V → V → Prop} (hr : IsOriented r)
    (w : V → ℤ) (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < score r w i) : ¬ P := by
  classical
  let n (i : V) := (w i).toNat
  have hn (i : V) : (n i : ℤ) = w i := Int.toNat_of_nonneg (hw i).le
  have indicator (s : Finset V) :
      (∑ j : V, (if j ∈ s then (1 : ℤ) else 0) * w j) = s.sum w := by
    have hf : Finset.univ.filter (fun j => j ∈ s) = s := by ext; simp
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hf]
  apply notP_of_weighted_gap hr n
  · intro i
    have := hn i
    have := hw i
    omega
  · intro i
    have h := hg i
    simp only [score, signedNeighbor, sub_mul, Finset.sum_sub_distrib, indicator] at h
    have h' : (((secondNeighbors r i).sum n : ℕ) : ℤ) <
        (((firstNeighbors r i).sum n : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum, hn] using sub_pos.mp h
    exact_mod_cast h'

/-- Insert an arc into a core neutral away from its tail. The two response
vectors are computed on the old graph: `a` pays the predecessors that acquire
a second neighbor, and `b` requests a uniform gap. Only the tail's new row
is needed for the sign test. The intermediate vectors need not be positive. -/
theorem notP_of_neutral_arc_refit {r : V → V → Prop} (hr : IsOriented r)
    {u v : V} (hne : u ≠ v) (huv : ¬ r u v) (hvu : ¬ r v u)
    (x a b : V → ℤ) (d : ℤ) (hd : 0 < d) (hx : 0 < x v)
    (neutral : ∀ i, i ≠ u → score r x i = 0)
    (pay : ∀ i, i ≠ u → score r a i =
      if r i u ∧ ¬ reached r i v then d else 0)
    (push : ∀ i, i ≠ u → score r b i = d) :
    let R := insertArc r u v
    let p := fun i => (d - a v) * x i + x v * a i
    let q := fun i => x v * b i + (-b v) * x i
    let g := score R p u
    let k := d * x v - score R q u
    (∀ i, 0 < (g * k) * p i + (g * g) * q i) → ¬ P := by
  classical
  let R := insertArc r u v
  let p := fun i => (d - a v) * x i + x v * a i
  let q := fun i => x v * b i + (-b v) * x i
  let g := score R p u
  let k := d * x v - score R q u
  let w := fun i => (g * k) * p i + (g * g) * q i
  change (∀ i, 0 < w i) → ¬ P
  intro test
  have off (z : V → ℤ) (i : V) (hi : i ≠ u) :
      score R z i = score r z i - (if r i u ∧ ¬ reached r i v then z v else 0) := by
    by_cases hl : r i u ∧ ¬ reached r i v
    · have e (j : V) : signedNeighbor R i j =
          signedNeighbor r i j - (if j = v then (1 : ℤ) else 0) := by
        simpa [R, hi, hl.1, hl.2] using coeff_insert hr hne huv hvu i j
      simp [score, e, sub_mul, Finset.sum_sub_distrib, ite_mul, hl]
    · have e (j : V) : signedNeighbor R i j = signedNeighbor r i j := by
        have hn : ¬ (r i u ∧ ¬ reached r i v ∧ j = v) :=
          fun h => hl ⟨h.1, h.2.1⟩
        simpa [R, hi, hn] using coeff_insert hr hne huv hvu i j
      simp [score, e, hl]
  have pv : p v = d * x v := by dsimp [p]; ring
  have qv : q v = 0 := by dsimp [q]; ring
  have hp (i : V) (hi : i ≠ u) : score R p i = 0 := by
    have e : score r p i = (d - a v) * score r x i + x v * score r a i :=
      score_mix r i _ _ x a
    rw [off p i hi, e, neutral i hi, pay i hi, pv]
    by_cases h : r i u ∧ ¬ reached r i v <;> simp [h, mul_comm]
  have hq (i : V) (hi : i ≠ u) : score R q i = d * x v := by
    have e : score r q i = x v * score r b i + (-b v) * score r x i :=
      score_mix r i _ _ b x
    rw [off q i hi, e, push i hi, neutral i hi, qv]
    simp [mul_comm]
  have uniform (i : V) : score R w i = (g * g) * (d * x v) := by
    change score R (fun j => (g * k) * p j + (g * g) * q j) i = _
    rw [score_mix]
    by_cases he : i = u
    · subst i
      change (g * (d * x v - score R q u)) * g + (g * g) * score R q u = _
      ring
    · rw [hp i he, hq i he]
      ring
  have hR : IsOriented R := by
    constructor
    · intro i h
      rcases h with old | ⟨e, f⟩
      · exact hr.loopless i old
      · exact hne (e.symm.trans f)
    · intro i j hij hji
      rcases hij with old | ⟨e, f⟩
      · rcases hji with back | ⟨ej, ei⟩
        · exact hr.asymmetric old back
        · exact hvu (by simpa only [ei, ej] using old)
      · rcases hji with back | ⟨ej, _⟩
        · exact hvu (by simpa only [e, f] using back)
        · exact hne (ej.symm.trans f)
  have ng : g ≠ 0 := by
    intro he
    have h := test v
    simp [w, he] at h
  letI : Nonempty V := ⟨u⟩
  apply refutes hR w test
  intro i
  rw [uniform]
  exact mul_pos (mul_self_pos.mpr ng) (mul_pos hd hx)

end NeutralArcSearch
```
