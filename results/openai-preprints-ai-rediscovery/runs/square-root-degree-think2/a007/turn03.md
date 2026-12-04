```lean
namespace PivotAntichain

open Polynomial
open scoped Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem normalized {κ : Type*} [Fintype κ] [J : Fintype (Cube κ)]
    (f : Cube κ → ℝ) (s : Finset κ) :
    fourierCoeff f s = @average _ J (fun x => f x * character s x) := by
  have swap (I : Fintype (Cube κ)) :
      @average _ I (fun x => f x * character s x) =
      @average _ J (fun x => f x * character s x) := by
    rw [Subsingleton.elim I J]
  unfold fourierCoeff
  exact swap _

private theorem coeff_test {κ : Type*} [Fintype κ] [J : Fintype (Cube κ)]
    (f : Cube κ → ℝ) (s : Finset κ) :
    fourierCoeff f s ≠ 0 ↔ (∑ x, f x * character s x) ≠ 0 := by
  rw [normalized (J := J), average]
  have hc : (Fintype.card (Cube κ) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube κ)).ne'
  simp [hc]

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
        _ ≤ (z i).natDegree + (∏ j ∈ s, z j).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ (insert i s).card := by
          simpa [hi, Nat.add_comm] using Nat.add_le_add (hz i) ih
  let G (s : Finset ι) : ℝ[X] :=
    C (∑ x, f x * character s x) * ∏ i ∈ s, z i
  have term (s : Finset ι) : (G s).natDegree ≤ fourierDegree f := by
    by_cases ha : (∑ x, f x * character s x) = 0
    · simp only [G, ha, map_zero, zero_mul, Polynomial.natDegree_zero, Nat.zero_le]
    have hdeg : s.card ≤ fourierDegree f := by
      unfold fourierDegree
      apply Finset.le_sup
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (coeff_test f s).2 ha⟩
    calc
      _ ≤ (C (∑ x, f x * character s x)).natDegree +
          (∏ i ∈ s, z i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ _ := by simpa only [Polynomial.natDegree_C, zero_add] using (hp s).trans hdeg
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

private theorem face_degree (f : Cube ι → ℝ) (x : Cube ι) (b : Bool)
    (hx : f x ≠ 0)
    (iso : ∀ y : Cube ι, (∀ i, x i ≠ b → y i = x i) → f y ≠ 0 → y = x) :
    (fiber x b).card ≤ fourierDegree f := by
  classical
  let z : ι → ℝ[X] := fun i =>
    if x i = b then C (sign b) * (X - 1) else C (sign (x i))
  have hz (i : ι) : (z i).natDegree ≤ 1 := by
    by_cases h : x i = b
    · cases b <;> simp [z, h, sign] <;> compute_degree
    · simp [z, h]
  have diag (i : ι) : 1 + C (sign (x i)) * z i =
      (if x i = b then (X : ℝ[X]) else 2) := by
    by_cases h : x i = b
    · cases b <;> simp [z, h, sign]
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
    have hc : (Finset.univ.filter (fun i => x i ≠ true)) = fiber x false := by
      ext i
      cases h : x i <;> simp [fiber, h]
    calc
      _ = ∏ i, if x i = true then U else V := by
        apply Finset.prod_congr rfl
        intro i _
        cases h : x i <;> simp [U, V, sign, sub_eq_add_neg]
      _ = _ := by
        rw [Finset.prod_ite]
        simp only [Finset.prod_const, hc, fiber]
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
    have H := congrArg (fun p : ℝ[X] => Polynomial.constantCoeff p) e
    simp only [kernelPoly, map_sum, map_mul, map_prod, map_one, map_add, map_zero] at H
    simpa using H
  have hg : (∑ x, g x) ≠ 0 := fun h => nonzero (by rw [fact, h, mul_zero])
  have H := kernel_degree f (fun _ => X) (fun _ => by simp)
  rw [fact, Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero a hu) (pow_ne_zero b hv)) hg,
    Polynomial.natDegree_mul (pow_ne_zero a hu) (pow_ne_zero b hv)] at H
  simp only [Polynomial.natDegree_pow, du, dv, mul_one] at H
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
        simp [mark, pivot, sign, sub_mul, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib] <;> ring
  have H : t.card ≤ fourierDegree f := by
    unfold fourierDegree
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (coeff_test f t).2 (fun h => hs (eqn.symm.trans h))⟩
  simpa [t, hn] using H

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
    have L := lift_degree f s ((coeff_test (pivot f) s).1 (Finset.mem_filter.mp hs).2)
    omega
  have H := antichain_degree (pivot f) mass anti
  omega

private noncomputable def step (g : ℤ → ℝ) (s : ℤ) : ℝ :=
  (g (s+1) + g (s-1)) / 2

private noncomputable def walk : ℕ → (ℤ → ℝ) → ℝ
  | 0, g => g 0
  | n+1, g => walk n (step g)

private noncomputable def down (n : ℕ) (g : ℤ → ℝ) (s : ℤ) : ℝ :=
  ((n : ℝ) + s) * g (s-1) / 2 + ((n : ℝ) - s) * g (s+1) / 2

private noncomputable def mag (s : ℤ) : ℝ := |(s : ℝ)|

private theorem walk_add (n : ℕ) (g h : ℤ → ℝ) :
    walk n (fun s => g s + h s) = walk n g + walk n h := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih =>
    change walk n (step (fun s => g s + h s)) = walk n (step g) + walk n (step h)
    rw [← ih (step g) (step h)]
    congr 1
    funext s
    simp only [step]
    ring

private theorem walk_mul (n : ℕ) (a : ℝ) (g : ℤ → ℝ) :
    walk n (fun s => a * g s) = a * walk n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    change walk n (step (fun s => a * g s)) = a * walk n (step g)
    rw [← ih (step g)]
    congr 1
    funext s
    simp only [step]
    ring

private theorem walk_parity (n : ℕ) (g h : ℤ → ℝ)
    (H : ∀ s : ℤ, s % 2 = (n : ℤ) % 2 → g s = h s) :
    walk n g = walk n h := by
  induction n generalizing g h with
  | zero => exact H 0 rfl
  | succ n ih =>
    apply ih
    intro s hs
    unfold step
    rw [H (s+1) (by push_cast; omega), H (s-1) (by push_cast; omega)]

private theorem down_comm (n : ℕ) (g : ℤ → ℝ) :
    step (down (n+1) g) = fun s => down n (step g) s + g s := by
  funext s
  simp [down, step] <;> ring

private theorem walk_down (n : ℕ) (g : ℤ → ℝ) :
    walk (n+1) (down (n+1) g) = ((n : ℝ)+1) * walk n g := by
  induction n generalizing g with
  | zero => norm_num [walk, down, step] <;> ring
  | succ n ih =>
    change walk (n+1) (step (down ((n+1)+1) g)) = _
    rw [down_comm, walk_add, ih]
    simp only [walk, Nat.cast_succ]
    ring

private theorem mag_ids (n : ℕ) (s : ℤ) (hs : s ≠ 0) :
    step mag s = mag s ∧ down n mag s = ((n : ℝ)-1) * mag s := by
  simp only [step, down, mag, Int.cast_add, Int.cast_sub, Int.cast_one]
  rcases lt_or_gt_of_ne hs with h | h
  · have q : (s : ℝ) ≤ -1 := by exact_mod_cast (show s ≤ -1 by omega)
    rw [abs_of_nonpos (show (s : ℝ)+1 ≤ 0 by linarith),
      abs_of_nonpos (show (s : ℝ)-1 ≤ 0 by linarith),
      abs_of_nonpos (show (s : ℝ) ≤ 0 by linarith)]
    constructor <;> ring
  · have q : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    rw [abs_of_nonneg (show 0 ≤ (s : ℝ)+1 by linarith),
      abs_of_nonneg (show 0 ≤ (s : ℝ)-1 by linarith),
      abs_of_nonneg (show 0 ≤ (s : ℝ) by linarith)]
    constructor <;> ring

private theorem even_walk (k : ℕ) :
    walk (2*k+2) mag = walk (2*k+1) mag := by
  change walk (2*k+1) (step mag) = _
  apply walk_parity
  intro s hs
  exact (mag_ids 0 s (by push_cast at hs; omega)).1

private theorem odd_ratio (k : ℕ) :
    (2*(k : ℝ)+2) * walk (2*k+3) mag =
    (2*(k : ℝ)+3) * walk (2*k+1) mag := by
  have H := walk_down (2*k+2) mag
  have eqn : walk (2*k+3) (down (2*k+3) mag) =
      walk (2*k+3) (fun s => (2*(k : ℝ)+2) * mag s) := by
    apply walk_parity
    intro s hs
    have h := (mag_ids (2*k+3) s (by push_cast at hs; omega)).2
    rw [h]
    push_cast
    ring
  change walk (2*k+3) (down (2*k+3) mag) =
    (((2*k+2 : ℕ) : ℝ)+1) * walk (2*k+2) mag at H
  rw [eqn, walk_mul, even_walk k] at H
  push_cast at H
  linarith only [H]

private theorem odd_bound (k : ℕ) :
    3 * (walk (2*k+1) mag)^2 ≤ 2*(2*(k : ℝ)+1)+1 := by
  induction k with
  | zero => norm_num [walk, step, mag]
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+3 by omega]
    push_cast
    have h : ((2*(k : ℝ)+2) * walk (2*k+3) mag)^2 =
        ((2*(k : ℝ)+3) * walk (2*k+1) mag)^2 :=
      congrArg (fun r : ℝ => r^2) (odd_ratio k)
    apply le_of_mul_le_mul_left (a := (2*(k : ℝ)+2)^2) _ (by positivity)
    nlinarith only [h, mul_nonneg (sq_nonneg (2*(k : ℝ)+3)) (sub_nonneg.mpr ih)]

private theorem walk_bound (n : ℕ) : 3 * (walk n mag)^2 ≤ 2*(n : ℝ)+1 := by
  by_cases hn : n = 0
  · subst n; norm_num [walk, mag]
  obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = 2*k+1 ∨ n = 2*k+2 :=
    ⟨(n-1)/2, by omega⟩
  · rw [hk]
    push_cast
    exact odd_bound k
  · rw [hk, even_walk]
    push_cast
    linarith only [odd_bound k]

private def spin (b : Bool) : ℤ := if b then -1 else 1

private theorem cast_spin (b : Bool) : ((spin b : ℤ) : ℝ) = sign b := by
  cases b <;> norm_num [spin, sign]

private def weight (S : Finset ι) (x : Cube ι) : ℤ := ∑ i ∈ S, spin (x i)

private def sw (i : ι) (x : Cube ι) : Cube ι :=
  fun j => if j = i then !(x j) else x j

private def toggle (i : ι) : Cube ι ≃ Cube ι where
  toFun := sw i
  invFun := sw i
  left_inv := by intro x; funext j; by_cases h : j = i <;> simp [sw, h]
  right_inv := by intro x; funext j; by_cases h : j = i <;> simp [sw, h]

private theorem raw_step (S : Finset ι) (i : ι) (hi : i ∉ S) (g : ℤ → ℝ) :
    (∑ x, g (weight (insert i S) x)) = ∑ x, step g (weight S x) := by
  classical
  let E := toggle i
  have old (x : Cube ι) : weight S (E x) = weight S x := by
    unfold weight
    apply Finset.sum_congr rfl
    intro j hj
    have h : j ≠ i := fun e => hi (e ▸ hj)
    simp [E, toggle, sw, h]
  have ins (x : Cube ι) : weight (insert i S) x = spin (x i) + weight S x := by
    simp [weight, hi]
  have flip_i (x : Cube ι) : E x i = !(x i) := by simp [E, toggle, sw]
  have pair (x : Cube ι) :
      g (weight (insert i S) x) + g (weight (insert i S) (E x)) =
      2 * step g (weight S x) := by
    simp only [ins, old, flip_i]
    cases h : x i <;> simp [spin, step, sub_eq_add_neg, add_comm] <;> ring
  have H : (∑ x, (g (weight (insert i S) x) + g (weight (insert i S) (E x)))) =
      ∑ x, 2 * step g (weight S x) := Finset.sum_congr rfl fun x _ => pair x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    E.sum_comp (fun x => g (weight (insert i S) x))] at H
  linarith only [H]

private theorem raw_walk (S : Finset ι) (g : ℤ → ℝ) :
    (∑ x, g (weight S x)) = (Fintype.card (Cube ι) : ℝ) * walk S.card g := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty => simp [weight, walk]
  | @insert i S hi ih =>
    rw [raw_step S i hi, ih (step g)]
    simp [hi, walk]

private theorem singleton_le_walk (f : Cube ι → ℝ) (hf : IsBoolean f) :
    singletonSum f ≤ walk (Fintype.card ι) mag := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  have one (i : ι) : fourierCoeff f {i} = c⁻¹ * ∑ x, f x * sign (x i) := by
    rw [normalized (J := (inferInstance : Fintype (Cube ι))), average]
    simp only [character, Finset.prod_singleton, c]
  calc
    singletonSum f = c⁻¹ * ∑ x, f x * (weight Finset.univ x : ℝ) := by
      unfold singletonSum
      simp only [one, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [weight, ← Finset.mul_sum, cast_spin]
    _ ≤ c⁻¹ * ∑ x : Cube ι, mag (weight Finset.univ x) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [c]; positivity)
      apply Finset.sum_le_sum
      intro x _
      rcases hf x with h | h
      · simpa [h, mag] using neg_le_abs (weight Finset.univ x : ℝ)
      · simpa [h, mag] using le_abs_self (weight Finset.univ x : ℝ)
    _ = _ := by
      rw [raw_walk]
      change c⁻¹ * (c * _) = _
      simp [← mul_assoc, hc]

theorem singletonSum_le_sqrt_of_antichain_pivots (f : Cube (Option ι) → ℝ)
    (hf : IsBoolean f) (mass : (∑ x, pivot f x) ≠ 0)
    (anti : ∀ x y, pivot f x ≠ 0 → pivot f y ≠ 0 →
      (∀ i, x i = true → y i = true) → x = y) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  have hd := degree_of_antichain_pivots f mass anti
  have hn : 2 * Fintype.card (Option ι) + 1 ≤ 3 * fourierDegree f := by
    rw [Fintype.card_option]
    omega
  have h : 2*(Fintype.card (Option ι) : ℝ)+1 ≤ 3*(fourierDegree f : ℝ) := by
    exact_mod_cast hn
  have sq : (walk (Fintype.card (Option ι)) mag)^2 ≤ (fourierDegree f : ℝ) := by
    linarith only [walk_bound (Fintype.card (Option ι)), h]
  calc
    _ ≤ walk (Fintype.card (Option ι)) mag := singleton_le_walk f hf
    _ ≤ |walk (Fintype.card (Option ι)) mag| := le_abs_self _
    _ = _ := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt sq

noncomputable def tally (w : ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ i, if x i = true then w i else 0

noncomputable def thresholdAt (w : ι → ℝ) (a t : ℝ) (y : Cube (Option ι)) : ℝ :=
  if t ≤ tally w (fun i => y (some i)) + (if y none = true then a else 0)
  then -1 else 1

private theorem tally_gap (w : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) (hw : ∀ i, a ≤ w i)
    (x y : Cube ι) (hxy : ∀ i, x i = true → y i = true) (hne : x ≠ y) :
    tally w x + a ≤ tally w y := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! e
    exact hne (funext e)
  have hxj : x j ≠ true := fun e => hj (e.trans (hxy j e).symm)
  have hyj : y j = true := by
    cases ex : x j <;> cases ey : y j <;> simp_all
  let D (i : ι) := (if y i = true then w i else 0) - (if x i = true then w i else 0)
  have pos (i : ι) : 0 ≤ D i := by
    by_cases e : x i = true
    · simp [D, e, hxy i e]
    · by_cases z : y i = true <;> simp [D, e, z, ha.trans (hw i)]
  have H : D j ≤ ∑ i, D i :=
    Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ j)
  have row : D j = w j := by simp [D, hxj, hyj]
  have total : (∑ i, D i) = tally w y - tally w x := by
    simp only [D, tally, Finset.sum_sub_distrib]
  linarith only [hw j, row, total, H]

theorem sharp_threshold_of_relevant_least_weight (w : ι → ℝ) (a t : ℝ)
    (ha : 0 ≤ a) (hw : ∀ i, a ≤ w i)
    (relevant : ∃ x : Cube ι, tally w x < t ∧ t ≤ tally w x + a) :
    singletonSum (thresholdAt w a t) ≤ Real.sqrt (fourierDegree (thresholdAt w a t)) := by
  classical
  have piv (x : Cube ι) : pivot (thresholdAt w a t) x =
      if tally w x < t ∧ t ≤ tally w x + a then 2 else 0 := by
    by_cases h : t ≤ tally w x
    · have h' : t ≤ tally w x + a := by linarith
      norm_num [pivot, thresholdAt, put, h, h', not_lt.mpr h]
    · have h' : tally w x < t := lt_of_not_ge h
      by_cases k : t ≤ tally w x + a <;>
        norm_num [pivot, thresholdAt, put, h, h', k]
  have active (x : Cube ι) (hx : pivot (thresholdAt w a t) x ≠ 0) :
      tally w x < t ∧ t ≤ tally w x + a := by
    by_contra h
    exact hx (by rw [piv, if_neg h])
  apply singletonSum_le_sqrt_of_antichain_pivots
  · intro y
    unfold thresholdAt
    split_ifs <;> simp
  · obtain ⟨x, hx⟩ := relevant
    apply ne_of_gt
    apply Finset.sum_pos'
    · intro y _
      rw [piv]
      split_ifs <;> norm_num
    · exact ⟨x, Finset.mem_univ _, by rw [piv, if_pos hx]; norm_num⟩
  · intro x y hx hy hxy
    by_contra hne
    exact (not_lt_of_ge ((active x hx).2.trans (tally_gap w a ha hw x y hxy hne)))
      (active y hy).1

end PivotAntichain
```
