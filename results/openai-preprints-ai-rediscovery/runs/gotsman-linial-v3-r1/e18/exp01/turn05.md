```lean
noncomputable def cgHits {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x => polynomialValue p x ≠ 0

def cgOnGraph {n d : ℕ} (I : Fin d → Fin n)
    (L : Fin d → MvPolynomial (Fin n) ℝ) (x : Cube n) : Prop :=
  ∀ j, cubeCoord x (I j) = polynomialValue (L j) x

noncomputable def cgOutside {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (I : Fin d → Fin n) (L R : Fin d → MvPolynomial (Fin n) ℝ) : Finset (Cube n) := by
  classical
  exact (cgHits p).filter fun x => ¬ cgOnGraph I L x ∧ ¬ cgOnGraph I R x

theorem cgCellFloorOfFloor {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (I : Fin d → Fin n) (L R : Fin d → MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d)
    (hL : ∀ j, (L j).totalDegree ≤ 1) (hR : ∀ j, (R j).totalDegree ≤ 1)
    (floorBound : ∀ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ d+2 →
      (cgHits q).Nonempty → 2^n ≤ 2^(d+2) * (cgHits q).card)
    (hout : (cgOutside p I L R).Nonempty) :
    2^n ≤ 2^(d+2) * (cgOutside p I L R).card := by
  classical
  obtain ⟨z, hz⟩ := hout
  obtain ⟨hpz, hLz, hRz⟩ := Finset.mem_filter.mp hz
  obtain ⟨i, hi⟩ := not_forall.mp hLz
  obtain ⟨j, hj⟩ := not_forall.mp hRz
  let A := MvPolynomial.X (I i) - L i
  let B := MvPolynomial.X (I j) - R j
  let q := p*A*B
  have ha : A.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hL i))
  have hb : B.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hR j))
  have hq : q.totalDegree ≤ d+2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp ha)) hb)
  have he (x : Cube n) : polynomialValue q x =
      polynomialValue p x * (cubeCoord x (I i) - polynomialValue (L i) x) *
        (cubeCoord x (I j) - polynomialValue (R j) x) := by
    simp [q, A, B, polynomialValue]
  have hits (r : MvPolynomial (Fin n) ℝ) (x : Cube n) :
      x ∈ cgHits r ↔ polynomialValue r x ≠ 0 := by simp [cgHits]
  have hzq : z ∈ cgHits q := (hits _ _).2 (by
    rw [he]
    exact mul_ne_zero (mul_ne_zero ((hits _ _).1 hpz) (sub_ne_zero.mpr hi))
      (sub_ne_zero.mpr hj))
  have sub : cgHits q ⊆ cgOutside p I L R := by
    intro x hx
    have hh := (hits _ _).1 hx
    rw [he] at hh
    obtain ⟨hpa, hbx⟩ := mul_ne_zero_iff.mp hh
    obtain ⟨hpx, hax⟩ := mul_ne_zero_iff.mp hpa
    exact Finset.mem_filter.mpr ⟨(hits _ _).2 hpx,
      fun h => hax (sub_eq_zero.mpr (h i)), fun h => hbx (sub_eq_zero.mpr (h j))⟩
  exact (floorBound q hq ⟨z,hzq⟩).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card sub))

#check MvPolynomial.as_sum
#check MvPolynomial.le_totalDegree
#check MvPolynomial.totalDegree_eq
#check MvPolynomial.totalDegree_sub
#check Finsupp.prod
#check Finsupp.sum
#check Finset.card_filter
#check Equiv.sum_comp
```
