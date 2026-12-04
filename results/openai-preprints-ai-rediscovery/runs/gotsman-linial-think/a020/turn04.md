```lean
private noncomputable def phaseMean {n : ℕ} (u : Cube n → ℝ) : ℝ :=
  (∑ z, u z) / (2 : ℝ)^n

private theorem phase_const {n : ℕ} (c : ℝ) :
    phaseMean (fun _ : Cube n => c) = c := by
  have hc : (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n := by simp [Cube]
  simp only [phaseMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  field_simp

private theorem phase_add {n : ℕ} (u w : Cube n → ℝ) :
    phaseMean (fun z => u z + w z) = phaseMean u + phaseMean w := by
  simp [phaseMean, Finset.sum_add_distrib, add_div]

private theorem phase_sub {n : ℕ} (u w : Cube n → ℝ) :
    phaseMean (fun z => u z - w z) = phaseMean u - phaseMean w := by
  simp [phaseMean, Finset.sum_sub_distrib, sub_div]

private theorem phase_right {n : ℕ} (u : Cube n → ℝ) (c : ℝ) :
    phaseMean (fun z => u z * c) = phaseMean u * c := by
  simp only [phaseMean, ← Finset.sum_mul]
  ring

private theorem phase_left {n : ℕ} (c : ℝ) (u : Cube n → ℝ) :
    phaseMean (fun z => c * u z) = c * phaseMean u := by
  simp only [phaseMean, ← Finset.mul_sum]
  ring

private theorem phase_sum {n : ℕ} {ι : Type*} [Fintype ι] (u : ι → Cube n → ℝ) :
    phaseMean (fun z => ∑ i, u i z) = ∑ i, phaseMean (u i) := by
  classical
  simp only [phaseMean, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem phase_nonneg {n : ℕ} (u : Cube n → ℝ) (h : ∀ z, 0 ≤ u z) :
    0 ≤ phaseMean u :=
  div_nonneg (Finset.sum_nonneg fun z _ => h z) (by positivity)

private theorem phase_jensen {n : ℕ} (u : Cube n → ℝ) :
    (phaseMean u)^2 ≤ phaseMean (fun z => (u z)^2) := by
  have he (z) : (u z - phaseMean u)^2 =
      (u z)^2 - u z * (2 * phaseMean u) + (phaseMean u)^2 := by ring
  have hh := phase_nonneg _ (fun z => sq_nonneg (u z - phaseMean u))
  simp only [he, phase_add, phase_sub, phase_right, phase_const] at hh
  nlinarith only [hh]

private theorem phase_flip {n : ℕ} (i : Fin n) (u : Cube n → ℝ) :
    phaseMean (fun z => u (flipAt i z)) = phaseMean u := by
  have hb (z : Cube n) : flipAt i (flipAt i z) = z := by
    funext j
    by_cases h : j = i <;> simp [flipAt, h]
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, hb, hb⟩
  exact congrArg (fun r : ℝ => r / (2 : ℝ)^n) (e.sum_comp u)

private theorem phase_coord_flip {n : ℕ} (i : Fin n) (z : Cube n) :
    cubeCoord (flipAt i z) i = -cubeCoord z i := by
  cases h : z i <;> simp [cubeCoord, flipAt, h]

private theorem phase_centered {n : ℕ} (i : Fin n) :
    phaseMean (fun z => cubeCoord z i) = 0 := by
  have h := phase_flip i (fun z => cubeCoord z i)
  simp only [phase_coord_flip, phaseMean, Finset.sum_neg_distrib, neg_div] at h
  unfold phaseMean
  linarith only [h]

private theorem phase_orth {n : ℕ} (i j : Fin n) :
    phaseMean (fun z => cubeCoord z i * cubeCoord z j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    have he (z : Cube n) : cubeCoord z i * cubeCoord z i = 1 := by
      cases h : z i <;> simp [cubeCoord, h]
    simp [he, phase_const]
  · have he (z : Cube n) : cubeCoord (flipAt i z) j = cubeCoord z j := by
      simp [cubeCoord, flipAt, Ne.symm hij]
    have h := phase_flip i (fun z => cubeCoord z i * cubeCoord z j)
    simp only [phase_coord_flip, he, neg_mul, phaseMean, Finset.sum_neg_distrib,
      neg_div] at h
    rw [if_neg hij]
    unfold phaseMean
    linarith only [h]

private theorem phase_bessel {n : ℕ} (u : Cube n → ℝ) :
    (∑ i : Fin n, (phaseMean (fun z => u z * cubeCoord z i))^2) ≤
      phaseMean (fun z => (u z)^2) := by
  classical
  let c (i : Fin n) := phaseMean (fun z => u z * cubeCoord z i)
  let R (z : Cube n) := ∑ i, cubeCoord z i * c i
  have dot (w : Cube n → ℝ) :
      phaseMean (fun z => w z * R z) =
        ∑ i, phaseMean (fun z => w z * cubeCoord z i) * c i := by
    simp only [R, Finset.mul_sum, ← mul_assoc, phase_sum, phase_right]
  have proj (i : Fin n) : phaseMean (fun z => R z * cubeCoord z i) = c i := by
    calc
      _ = phaseMean (fun z => cubeCoord z i * R z) := by simp only [mul_comm]
      _ = _ := (dot (fun z => cubeCoord z i)).trans (by simp [phase_orth, ite_mul])
  have huv : phaseMean (fun z => u z * R z) = ∑ i, (c i)^2 := by
    simpa only [c, pow_two] using dot u
  have hrr : phaseMean (fun z => R z * R z) = ∑ i, (c i)^2 := by
    rw [dot]
    simp only [proj, pow_two]
  have he (z) : (u z - R z)^2 =
      (u z)^2 - (u z * R z + u z * R z) + R z * R z := by ring
  have hh := phase_nonneg _ (fun z => sq_nonneg (u z - R z))
  simp only [he, phase_add, phase_sub, huv, hrr] at hh
  change (∑ i, (c i)^2) ≤ _
  linarith only [hh]

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

def phaseStep {n : ℕ} (v : Fin n → G) (z : Cube n) : G :=
  ∑ i, if z i then v i else 0

noncomputable def phaseEnergy (F : G → ℝ) (t : G) : ℝ :=
  ∑ x, (F (x + t) - F x)^2

private theorem phase_step_flip {n : ℕ} (v : Fin n → G) (i : Fin n) (z : Cube n)
    (hz : z i = false) : phaseStep v (flipAt i z) = phaseStep v z + v i := by
  classical
  calc
    _ = ∑ j, ((if z j then v j else 0) + (if j = i then v i else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [flipAt, hz]
      · simp [flipAt, h]
    _ = _ := by simp [phaseStep, Finset.sum_add_distrib]

private theorem phase_translate (w : G → ℝ) (t : G) :
    (∑ x, w (x+t)) = ∑ x, w x := by
  let e : G ≃ G := ⟨(· + t), (· - t), fun x => by simp, fun x => by simp⟩
  exact e.sum_comp w

private theorem phase_sq_sum (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ s, w i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (w i)^2 := by
  have row (i : ℕ) :
      2 * w i * (∑ j ∈ s, w j) ≤ (s.card : ℝ) * (w i)^2 + ∑ j ∈ s, (w j)^2 := by
    have hh := Finset.sum_le_sum (s := s) (fun j _ =>
      show 2*w i*w j ≤ (w i)^2 + (w j)^2 by nlinarith only [sq_nonneg (w i-w j)])
    simpa only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul] using hh
  have hh := Finset.sum_le_sum (s := s) (fun i _ => row i)
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul] at hh
  nlinarith only [hh]

private theorem phase_path (F : G → ℝ) (v : G) (m : ℕ) :
    phaseEnergy F (m • v) ≤ (m : ℝ)^2 * phaseEnergy F v := by
  classical
  have tel (x : G) (k : ℕ) :
      (∑ j ∈ Finset.range k, (F ((x + j • v) + v) - F (x + j • v))) =
        F (x + k • v) - F x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, succ_nsmul, ← add_assoc]
      ring
  have shift (j : ℕ) :
      (∑ x : G, (F ((x + j • v) + v) - F (x + j • v))^2) = phaseEnergy F v :=
    phase_translate (fun x => (F (x+v)-F x)^2) _
  calc
    _ ≤ ∑ x : G, (m : ℝ) * ∑ j ∈ Finset.range m,
        (F ((x + j • v) + v) - F (x + j • v))^2 := by
      apply Finset.sum_le_sum
      intro x _
      rw [← tel x m]
      simpa only [Finset.card_range] using
        phase_sq_sum (Finset.range m) (fun j => F ((x+j • v)+v) - F (x+j • v))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [shift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- Long coordinate cuts are controlled by short diagonal cuts on a finite
abelian group. For a Boolean-valued score each energy is four times the
disagreement count. In particular, on a torus of side `2*m`, taking `m` near
`sqrt n` converts `O(d)` crossings per diagonal cycle into `O(d*sqrt n)`
total antipodal influence. -/
theorem phaseLongCutBound {n : ℕ} (v : Fin n → G) (m : ℕ) (F : G → ℝ) (A : ℝ)
    (hA : ∀ z : Cube n, phaseEnergy F (phaseStep v z) ≤ A) :
    (∑ i, phaseEnergy F (m • v i)) ≤
      (6 * (n : ℝ) + 12 * (m : ℝ)^2) * A := by
  classical
  let U (x : G) (z : Cube n) := F (x + phaseStep v z)
  let g (x : G) := phaseMean (U x)
  let a (i : Fin n) (x : G) := phaseMean (fun z => U x z * cubeCoord z i)
  let D (x : G) := phaseMean (fun z => (U x z - F x)^2)
  have total : (∑ x, D x) ≤ A := by
    change (∑ x, phaseMean (fun z => (U x z - F x)^2)) ≤ A
    rw [← phase_sum, ← phase_const (n := n) A]
    unfold phaseMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum fun z _ => hA z
  have err (x : G) : (g x - F x)^2 ≤ D x := by
    simpa only [phase_sub, phase_const, g, D] using phase_jensen (fun z => U x z - F x)
  have coeff (x : G) : (∑ i, (a i x)^2) ≤ D x := by
    simpa only [sub_mul, phase_sub, phase_left, phase_centered, mul_zero,
      sub_zero, a, D] using phase_bessel (fun z => U x z - F x)
  have edge (i : Fin n) (x : G) : g (x + v i) - g x = a i (x + v i) + a i x := by
    have hh : g (x+v i) - a i (x+v i) = g x + a i x := by
      dsimp only [g, a]
      rw [← phase_sub, ← phase_add]
      refine Eq.trans ?_ (phase_flip i (fun z => U x z + U x z * cubeCoord z i))
      apply congrArg (phaseMean (n := n))
      funext z
      rw [phase_coord_flip]
      cases hz : z i with
      | false =>
        dsimp only [U]
        rw [phase_step_flip v i z hz]
        simp [cubeCoord, hz, add_assoc, add_comm, add_left_comm]
        <;> ring
      | true => simp [cubeCoord, hz]
    linarith only [hh]
  have short (i : Fin n) : phaseEnergy g (v i) ≤ 4 * ∑ x, (a i x)^2 := by
    calc
      _ ≤ ∑ x, 2 * ((a i (x+v i))^2 + (a i x)^2) := by
        apply Finset.sum_le_sum
        intro x _
        rw [edge]
        nlinarith only [sq_nonneg (a i (x+v i) - a i x)]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, phase_translate (fun x => (a i x)^2)]
        ring
  have eall : (∑ x, (g x-F x)^2) ≤ A :=
    (Finset.sum_le_sum fun x _ => err x).trans total
  have aall : (∑ i, ∑ x, (a i x)^2) ≤ A := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun x _ => coeff x).trans total
  have three (p q r s : ℝ) :
      (p-s)^2 ≤ 3 * ((q-p)^2 + (q-r)^2 + (r-s)^2) := by
    nlinarith only [sq_nonneg ((p-q)-(q-r)), sq_nonneg ((p-q)-(r-s)),
      sq_nonneg ((q-r)-(r-s))]
  have one (i : Fin n) : phaseEnergy F (m • v i) ≤
      6*A + (12*(m : ℝ)^2) * (∑ x, (a i x)^2) := by
    let t := m • v i
    calc
      _ ≤ ∑ x, 3 * ((g (x+t)-F (x+t))^2 + (g (x+t)-g x)^2 + (g x-F x)^2) :=
        Finset.sum_le_sum fun x _ => three (F (x+t)) (g (x+t)) (g x) (F x)
      _ = 3 * (2*(∑ x, (g x-F x)^2) + phaseEnergy g t) := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib, phase_translate (fun x => (g x - F x)^2),
          phaseEnergy]
        ring
      _ ≤ _ := by
        dsimp only [t]
        linarith only [eall, phase_path g (v i) m,
          mul_le_mul_of_nonneg_left (short i) (sq_nonneg (m : ℝ))]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => one i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left aall (show 0 ≤ 12*(m : ℝ)^2 by positivity)]

end
```
