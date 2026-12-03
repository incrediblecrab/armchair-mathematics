```lean
namespace PooledGlue

variable {V : Type} [Fintype V]

def residual (R : Matrix V V ℤ) (c : V → ℤ) (j : V) : ℤ :=
  ∑ k, c k * R k j

def Glues (R : Matrix V V ℤ) : Prop :=
  ∃ c : V → ℤ, (∀ k, 0 ≤ c k) ∧ (∃ k, 0 < c k) ∧
    ∀ j, residual R c j ≤ 0

theorem residual_combine (R : Matrix V V ℤ) (a b : ℤ)
    (u v : V → ℤ) (j : V) :
    residual R (fun k => a * u k + b * v k) j =
      a * residual R u j + b * residual R v j := by
  simp only [residual, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem eliminate (R : Matrix V V ℤ) (hoff : ∀ i j, j ≠ i → R i j ≤ 0)
    (hng : ¬ Glues R) (s : Finset V) (i : V) :
    ∃ c : V → ℤ, (∀ k, 0 ≤ c k) ∧ 0 < c i ∧
      (∀ j, j ≠ i → residual R c j ≤ 0) ∧
      (∀ j ∈ s, j ≠ i → residual R c j = 0) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    refine ⟨fun k => if k = i then 1 else 0,
      fun k => by by_cases h : k = i <;> simp [h], by simp, ?_, by simp⟩
    intro j hji
    simpa [residual, ite_mul] using hoff i j hji
  | @insert p s hps ih =>
    obtain ⟨u, hu, hui, huo, huz⟩ := ih i
    by_cases hip : i = p
    · subst i
      exact ⟨u, hu, hui, huo, fun j hj hjp =>
        huz j ((Finset.mem_insert.mp hj).resolve_left hjp) hjp⟩
    obtain ⟨v, hv, hvp, hvo, hvz⟩ := ih p
    let a := residual R v p
    let b := -residual R u p
    have ha : 0 < a := by
      by_contra! h
      apply hng
      refine ⟨v, hv, ⟨p, hvp⟩, fun j => ?_⟩
      by_cases hj : j = p
      · simpa [hj, a] using h
      · exact hvo j hj
    have hb : 0 ≤ b := neg_nonneg.mpr (huo p (Ne.symm hip))
    have hz : a * residual R u p + b * residual R v p = 0 := by
      dsimp [a,b]
      ring
    refine ⟨fun k => a * u k + b * v k,
      fun k => add_nonneg (mul_nonneg ha.le (hu k)) (mul_nonneg hb (hv k)),
      add_pos_of_pos_of_nonneg (mul_pos ha hui) (mul_nonneg hb (hv i)), ?_, ?_⟩
    · intro j hji
      rw [residual_combine]
      by_cases hjp : j = p
      · subst j
        exact hz.le
      · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (huo j hji))
          (mul_nonpos_of_nonneg_of_nonpos hb (hvo j hjp))
    · intro j hj hji
      rw [residual_combine]
      by_cases hjp : j = p
      · subst j
        exact hz
      · have hjs := (Finset.mem_insert.mp hj).resolve_left hjp
        rw [huz j hjs hji, hvz j hjs hjp]
        ring

variable [DecidableEq V]

theorem positive_multiple (R : Matrix V V ℤ)
    (hoff : ∀ i j, j ≠ i → R i j ≤ 0) (hng : ¬ Glues R) :
    ∃ (C : Matrix V V ℤ) (d : ℤ), 0 < d ∧
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, 0 < C i i) ∧ C * R = d • 1 := by
  choose c hc hci ho hz using eliminate R hoff hng Finset.univ
  let a i := residual R (c i) i
  have ha (i : V) : 0 < a i := by
    by_contra! h
    apply hng
    refine ⟨c i, hc i, ⟨i, hci i⟩, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact h
    · exact ho i j hj
  let m i := ∏ k ∈ (Finset.univ : Finset V).erase i, a k
  have hm (i : V) : 0 < m i := Finset.prod_pos fun k _ => ha k
  refine ⟨Matrix.of (fun i j => m i * c i j), ∏ i, a i,
    Finset.prod_pos (fun i _ => ha i),
    fun i j => mul_nonneg (hm i).le (hc i j),
    fun i => mul_pos (hm i) (hci i), ?_⟩
  ext i j
  change (∑ k, (m i * c i k) * R k j) = _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  change m i * residual R (c i) j = _
  by_cases he : j = i
  · subst j
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, m, a] using
      Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
  · simp [hz i j (Finset.mem_univ j) he, Matrix.smul_apply, Matrix.one_apply,
        Ne.symm he, he]

theorem scalar_swap {A B : Matrix V V ℤ} {d : ℤ} (hd : 0 < d)
    (h : A * B = d • 1) : B * A = d • 1 := by
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hh
  have hA : A.det ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hh
    exact (pow_ne_zero _ hd.ne') hh.symm
  have hc : A * (B * A) = A * (d • 1) := by
    rw [← mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have he : (A.adjugate * A) * (B * A) = (A.adjugate * A) * (d • 1) := by
    simpa only [mul_assoc] using congrArg (fun Z => A.adjugate * Z) hc
  rw [Matrix.adjugate_mul] at he
  simp only [Matrix.smul_mul, one_mul] at he
  ext i j
  apply mul_left_cancel₀ hA
  simpa only [Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun Z : Matrix V V ℤ => Z i j) he

theorem weights_of_no_glue (Y M : Matrix V V ℤ)
    (hY : ∀ i j, 0 ≤ Y i j) (hrow : ∀ i, ∃ j, 0 < Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0)
    (hng : ¬ Glues (Y * M)) :
    ∃ (x : V → ℤ) (d : ℤ), 0 < d ∧ (∀ i, 0 < x i) ∧
      ∀ i, M.mulVec x i = d := by
  obtain ⟨C,d,hd,hC,hdiag,hCR⟩ := positive_multiple (Y * M) hoff hng
  let X := C * Y
  have hXM : X * M = d • 1 := by simpa only [X, mul_assoc] using hCR
  have hMX := scalar_swap hd hXM
  have hxij (i j : V) : 0 ≤ X i j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hC i k) (hY k j)
  refine ⟨X.mulVec (fun _ => 1), d, hd, fun i => ?_, fun i => ?_⟩
  · obtain ⟨j,hj⟩ := hrow i
    have hx : 0 < X i j :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hC i k) (hY k j))
        ⟨i, Finset.mem_univ _, mul_pos (hdiag i) hj⟩
    change 0 < ∑ k, X i k * 1
    simpa only [mul_one] using
      (Finset.sum_pos' (fun k _ => hxij i k) ⟨j, Finset.mem_univ _, hx⟩)
  · rw [Matrix.mulVec_mulVec, hMX, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp

end PooledGlue
```
