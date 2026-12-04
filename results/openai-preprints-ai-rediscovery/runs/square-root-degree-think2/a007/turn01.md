```lean
namespace PivotAntichain

open Polynomial
open scoped Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def fiber (x : Cube ι) (b : Bool) : Finset ι :=
  Finset.univ.filter (fun i => x i = b)

private noncomputable def kernelPoly (f : Cube ι → ℝ) (z : ι → ℝ[X]) : ℝ[X] :=
  ∑ x, C (f x) * ∏ i, (1 + C (sign (x i)) * z i)

private theorem kernel_expansion (f : Cube ι → ℝ) (z : ι → ℝ[X]) :
    kernelPoly f z = ∑ s : Finset ι,
      C (∑ x, f x * character s x) * ∏ i ∈ s, z i := by
  classical
  calc
    _ = ∑ x : Cube ι, ∑ s : Finset ι,
        (C (f x) * ∏ i ∈ s, C (sign (x i))) * ∏ i ∈ s, z i := by
      simp [kernelPoly, Finset.prod_one_add, Finset.prod_mul_distrib,
        Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [character, map_sum, map_prod, Finset.sum_mul]

private theorem kernel_degree (f : Cube ι → ℝ) (z : ι → ℝ[X])
    (hz : ∀ i, (z i).natDegree ≤ 1) :
    (kernelPoly f z).natDegree ≤ fourierDegree f := by
  classical
  have hp (s : Finset ι) : (∏ i ∈ s, z i).natDegree ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      calc
        _ ≤ (z i).natDegree + (∏ j ∈ s, z j).natDegree := by
          apply Polynomial.natDegree_mul_le
        _ ≤ (insert i s).card := by
          simpa [hi, Nat.add_comm] using Nat.add_le_add (hz i) ih
  let G (s : Finset ι) : ℝ[X] :=
    C (∑ x, f x * character s x) * ∏ i ∈ s, z i
  have term (s : Finset ι) : (G s).natDegree ≤ fourierDegree f := by
    by_cases ha : (∑ x, f x * character s x) = 0
    · simp [G, ha]
    have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
    have hdeg : s.card ≤ fourierDegree f := by
      unfold fourierDegree
      apply Finset.le_sup
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero hc) ha⟩
    calc
      _ ≤ (C (∑ x, f x * character s x)).natDegree +
          (∏ i ∈ s, z i).natDegree := by
        apply Polynomial.natDegree_mul_le
      _ ≤ _ := by simpa using (hp s).trans hdeg
  have sums (U : Finset (Finset ι)) :
      (∑ s ∈ U, G s).natDegree ≤ fourierDegree f := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert s U hs ih =>
      rw [Finset.sum_insert hs]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (term s) ih)
  rw [kernel_expansion]
  exact sums Finset.univ

private theorem split_prod (x : Cube ι) (b : Bool) (U V : ℝ[X]) :
    (∏ i, if x i = b then U else V) =
      U ^ (fiber x b).card * V ^ (fiber x (!b)).card := by
  classical
  have hc : (Finset.univ.filter (fun i => x i ≠ b)) = fiber x (!b) := by
    ext i
    cases b <;> cases h : x i <;> simp [fiber, h]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, hc, fiber]

-- An isolated nonzero vertex on a face forces degree at least its dimension.
private theorem face_degree (f : Cube ι → ℝ) (x : Cube ι) (b : Bool)
    (hx : f x ≠ 0)
    (iso : ∀ y : Cube ι, (∀ i, x i ≠ b → y i = x i) → f y ≠ 0 → y = x) :
    (fiber x b).card ≤ fourierDegree f := by
  classical
  let z : ι → ℝ[X] := fun i =>
    if x i = b then C (sign b) * (X - 1) else C (sign (x i))
  have hz (i : ι) : (z i).natDegree ≤ 1 := by
    by_cases h : x i = b
    · cases b <;> simp [z, h, sign] <;> compute_degree <;> norm_num
    · simp [z, h]
  have diag (i : ι) : 1 + C (sign (x i)) * z i =
      (if x i = b then (X : ℝ[X]) else 2) := by
    by_cases h : x i = b
    · cases b <;> simp [z, h, sign] <;> ring
    · simp only [z, if_neg h]
      cases h' : x i <;> norm_num [sign]
  have off (y : Cube ι) (hy : y ≠ x) :
      C (f y) * (∏ i, (1 + C (sign (y i)) * z i)) = 0 := by
    by_cases h : f y = 0
    · simp [h]
    have bad : ¬ ∀ i, x i ≠ b → y i = x i := fun a => hy (iso y a h)
    push_neg at bad
    obtain ⟨i, hi, hij⟩ := bad
    apply mul_eq_zero.mpr
    right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [z, if_neg hi]
    cases ha : x i <;> cases hb : y i <;> simp [ha, hb, sign] at hij ⊢
  have main : kernelPoly f z =
      C (f x) * (X ^ (fiber x b).card * 2 ^ (fiber x (!b)).card) := by
    unfold kernelPoly
    rw [Finset.sum_eq_single x]
    · simp only [diag, split_prod]
    · exact fun y _ hy => off y hy
    · simp
  have hC : (C (f x) : ℝ[X]) ≠ 0 := by simpa using hx
  have hX : (X : ℝ[X]) ^ (fiber x b).card ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have h2 : (2 : ℝ[X]) ^ (fiber x (!b)).card ≠ 0 := pow_ne_zero _ (by norm_num)
  have H := kernel_degree f z hz
  rw [main, Polynomial.natDegree_mul hC (mul_ne_zero hX h2),
    Polynomial.natDegree_mul hX h2] at H
  simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add] at H
  omega

-- Vanishing on two opposite Hamming balls gives two factors of the same
-- univariate polynomial. Nonzero signed mass keeps that polynomial nonzero.
theorem two_ball_degree (f : Cube ι → ℝ) (mass : (∑ x, f x) ≠ 0)
    (a b : ℕ) (support : ∀ x, f x ≠ 0 →
      a ≤ (fiber x true).card ∧ b ≤ (fiber x false).card) :
    a + b ≤ fourierDegree f := by
  classical
  let U : ℝ[X] := 1 - X
  let V : ℝ[X] := 1 + X
  have du : U.natDegree = 1 := by dsimp [U]; compute_degree <;> norm_num
  have dv : V.natDegree = 1 := by dsimp [V]; compute_degree <;> norm_num
  have hu : U ≠ 0 := by intro e; simp [e] at du
  have hv : V ≠ 0 := by intro e; simp [e] at dv
  have prod (x : Cube ι) : (∏ i, (1 + C (sign (x i)) * (X : ℝ[X]))) =
      U ^ (fiber x true).card * V ^ (fiber x false).card := by
    have bit (i : ι) : 1 + C (sign (x i)) * (X : ℝ[X]) =
        (if x i = true then U else V) := by
      cases h : x i <;> simp [h, U, V, sign, sub_eq_add_neg]
    simpa only [bit] using
      (show (∏ i, (if x i = true then U else V)) = _ from split_prod x true U V)
  let g (x : Cube ι) : ℝ[X] := C (f x) *
    (U ^ ((fiber x true).card - a) * V ^ ((fiber x false).card - b))
  have fact : kernelPoly f (fun _ => X) = (U ^ a * V ^ b) * ∑ x, g x := by
    unfold kernelPoly
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [prod]
    by_cases hx : f x = 0
    · simp [g, hx]
    obtain ⟨ha, hb⟩ := support x hx
    calc
      _ = C (f x) * ((U ^ a * U ^ ((fiber x true).card - a)) *
          (V ^ b * V ^ ((fiber x false).card - b))) := by
        rw [← pow_add, ← pow_add, show a + ((fiber x true).card - a) = _ from
          Nat.add_sub_of_le ha, show b + ((fiber x false).card - b) = _ from
          Nat.add_sub_of_le hb]
      _ = _ := by dsimp only [g]; ac_rfl
  have nonzero : kernelPoly f (fun _ => X) ≠ 0 := by
    intro e
    apply mass
    simpa [kernelPoly] using congrArg (fun p : ℝ[X] => Polynomial.constantCoeff p) e
  have hg : (∑ x, g x) ≠ 0 := fun h => nonzero (by rw [fact, h, mul_zero])
  have H := kernel_degree f (fun _ => X) (fun _ => by simp)
  rw [fact, Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero a hu) (pow_ne_zero b hv)) hg,
    Polynomial.natDegree_mul (pow_ne_zero a hu) (pow_ne_zero b hv)] at H
  simp only [Polynomial.natDegree_pow, du, dv, mul_one, one_mul] at H
  omega

private theorem antichain_degree (f : Cube ι → ℝ) (mass : (∑ x, f x) ≠ 0)
    (anti : ∀ x y, f x ≠ 0 → f y ≠ 0 →
      (∀ i, x i = true → y i = true) → x = y) :
    2 * Fintype.card ι ≤ 3 * fourierDegree f := by
  classical
  have faces (x : Cube ι) (hx : f x ≠ 0) (b : Bool) :
      (fiber x b).card ≤ fourierDegree f := by
    apply face_degree f x b hx
    intro y fixed hy
    cases b with
    | false =>
      symm
      apply anti x y hx hy
      intro i hi
      exact (fixed i (by simp [hi])).trans hi
    | true =>
      apply anti y x hy hx
      intro i hi
      cases h : x i with
      | true => rfl
      | false =>
        have e := fixed i (by simp [h])
        simp [hi, h] at e
  have count (x : Cube ι) :
      (fiber x true).card + (fiber x false).card = Fintype.card ι := by
    have e : fiber x false = (fiber x true)ᶜ := by
      ext i
      cases h : x i <;> simp [fiber, h]
    rw [e, Finset.card_compl]
    have h := Finset.card_le_univ (fiber x true)
    omega
  let k := Fintype.card ι - fourierDegree f
  have H := two_ball_degree f mass k k (by
    intro x hx
    have ht := faces x hx true
    have hf := faces x hx false
    have hc := count x
    dsimp only [k]
    omega)
  dsimp only [k] at H
  omega

private def put (b : Bool) (x : Cube ι) : Cube (Option ι)
  | none => b
  | some i => x i

noncomputable def pivot (f : Cube (Option ι) → ℝ) (x : Cube ι) : ℝ :=
  f (put false x) - f (put true x)

private def emb (ι : Type*) : ι ↪ Option ι where
  toFun := some
  inj' := fun _ _ h => Option.some.inj h

private theorem lift_degree (f : Cube (Option ι) → ℝ) (s : Finset ι)
    (hs : (∑ x, pivot f x * character s x) ≠ 0) :
    s.card + 1 ≤ fourierDegree f := by
  classical
  let t := insert (none : Option ι) (s.map (emb ι))
  have hn : (none : Option ι) ∉ s.map (emb ι) := by simp [Finset.mem_map, emb]
  let E : (Bool × Cube ι) ≃ Cube (Option ι) :=
    { toFun := fun p => put p.1 p.2
      invFun := fun y => (y none, fun i => y (some i))
      left_inv := by rintro ⟨b, x⟩; rfl
      right_inv := by intro y; funext j; cases j <;> rfl }
  have mark (b : Bool) (x : Cube ι) :
      character t (put b x) = sign b * character s x := by
    simp only [t, character, Finset.prod_insert hn, Finset.prod_map] <;> rfl
  have eqn : (∑ y, f y * character t y) = ∑ x, pivot f x * character s x := by
    calc
      _ = ∑ p : Bool × Cube ι, f (put p.1 p.2) * character t (put p.1 p.2) :=
        (E.sum_comp (fun y => f y * character t y)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [Fintype.sum_bool, mark, pivot, sign, sub_mul, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib] <;> ring
  have hc : (Fintype.card (Cube (Option ι)) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube (Option ι))).ne'
  have H : t.card ≤ fourierDegree f := by
    unfold fourierDegree
    apply Finset.le_sup
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold fourierCoeff average
    rw [eqn]
    exact mul_ne_zero (inv_ne_zero hc) hs
  simpa [t, hn] using H

-- In particular this applies at a least-weight relevant input of a unate
-- linear threshold gate: its pivotal assignments form an antichain.
theorem degree_of_antichain_pivots (f : Cube (Option ι) → ℝ)
    (mass : (∑ x, pivot f x) ≠ 0)
    (anti : ∀ x y, pivot f x ≠ 0 → pivot f y ≠ 0 →
      (∀ i, x i = true → y i = true) → x = y) :
    2 * Fintype.card ι + 3 ≤ 3 * fourierDegree f := by
  classical
  have hpos : 1 ≤ fourierDegree f := by
    simpa using lift_degree f ∅ (by simpa [character] using mass)
  have hd : fourierDegree (pivot f) ≤ fourierDegree f - 1 := by
    apply Finset.sup_le
    intro s hs
    have h := (Finset.mem_filter.mp hs).2
    have raw : (∑ x, pivot f x * character s x) ≠ 0 := by
      intro e
      exact h (by simp [fourierCoeff, average, e])
    have L := lift_degree f s raw
    omega
  have H := antichain_degree (pivot f) mass anti
  omega

end PivotAntichain
```
