```lean
namespace AnnealedGate

open Polynomial

abbrev Poly := Polynomial ℝ

noncomputable def response {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Finset ι → ℝ) (u : ι → Poly) : Poly :=
  ∑ s : Finset ι, C (a s) * ∏ j ∈ s, u j

-- Each node chooses its own gate. There is no selector input, hence no
-- degree cost for switching between the two gate types.
inductive Tree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Bool → Finset ι → ℝ) : ℕ → Poly → Prop
  | input : Tree A 0 X
  | pin (b : Bool) : Tree A 0 (C (sign b))
  | node {k : ℕ} (b : Bool) (u : ι → Poly) (hu : ∀ i, Tree A k (u i)) :
      Tree A (k+1) (response (A b) u)

private inductive Blend (s : Poly → Prop) : Poly → Prop
  | atom {p : Poly} (hp : s p) : Blend s p
  | mix {p q : Poly} (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
      (hp : Blend s p) (hq : Blend s q) :
      Blend s (C w * p + C (1-w) * q)

private theorem update_mix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Finset ι → ℝ) (u : ι → Poly) (i : ι) (p q : Poly) (w : ℝ) :
    response a (Function.update u i (C w * p + C (1-w) * q)) =
      C w * response a (Function.update u i p) +
      C (1-w) * response a (Function.update u i q) := by
  classical
  unfold response
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ s
  · have factor (r : Poly) :
        (∏ j ∈ s, Function.update u i r j) = r * ∏ j ∈ s.erase i, u j := by
      calc
        _ = Function.update u i r i *
            ∏ j ∈ s.erase i, Function.update u i r j :=
          (Finset.mul_prod_erase s (Function.update u i r) hi).symm
        _ = _ := by
          rw [Function.update_self]
          exact congrArg (r * ·) (Finset.prod_congr rfl fun j hj =>
            Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)
    simp only [factor]
    ring
  · have unchanged (r : Poly) :
        (∏ j ∈ s, Function.update u i r j) = ∏ j ∈ s, u j := by
      apply Finset.prod_congr rfl
      intro j hj
      exact Function.update_of_ne (fun h => hi (h ▸ hj)) _ _
    simp only [unchanged, map_sub, map_one]
    ring

private theorem independent_children {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Bool → Finset ι → ℝ} {k : ℕ} (b : Bool) (u : ι → Poly)
    (hu : ∀ i, Blend (Tree A k) (u i)) :
    Blend (Tree A (k+1)) (response (A b) u) := by
  classical
  have work (s : Finset ι) (v : ι → Poly)
      (hs : ∀ i ∈ s, Blend (Tree A k) (v i))
      (hc : ∀ i, i ∉ s → Tree A k (v i)) :
      Blend (Tree A (k+1)) (response (A b) v) := by
    induction s using Finset.induction_on generalizing v with
    | empty =>
      exact Blend.atom (Tree.node b v fun i => hc i (by simp))
    | @insert i s hi ih =>
      have one (p : Poly) (hp : Blend (Tree A k) p) :
          Blend (Tree A (k+1)) (response (A b) (Function.update v i p)) := by
        induction hp with
        | atom h =>
          apply ih
          · intro j hj
            have hji : j ≠ i := fun e => hi (e ▸ hj)
            rw [Function.update_of_ne hji]
            exact hs j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases hji : j = i
            · subst j
              simpa using h
            · rw [Function.update_of_ne hji]
              exact hc j (by simp [hji, hj])
        | mix w h0 h1 _ _ ihp ihq =>
          rw [update_mix]
          exact Blend.mix w h0 h1 ihp ihq
      have same : Function.update v i (v i) = v := by
        funext j
        by_cases h : j = i
        · subst j; simp
        · exact Function.update_of_ne h _ _
      simpa only [same] using one (v i) (hs i (Finset.mem_insert_self i s))
  exact work Finset.univ u (fun i _ => hu i)
    (fun i h => (h (Finset.mem_univ i)).elim)

private theorem pick_slope {s : Poly → Prop} {z : Poly} (hz : Blend s z) :
    ∃ p, s p ∧ z.derivative.eval 0 ≤ p.derivative.eval 0 := by
  induction hz with
  | atom h => exact ⟨_, h, le_rfl⟩
  | @mix p q w h0 h1 _ _ ihp ihq =>
    obtain ⟨P, hP, hp⟩ := ihp
    obtain ⟨Q, hQ, hq⟩ := ihq
    have he : (C w * p + C (1-w) * q).derivative.eval 0 =
        w * p.derivative.eval 0 + (1-w) * q.derivative.eval 0 := by
      simp [Polynomial.derivative_mul]
    rw [he]
    rcases le_total (p.derivative.eval 0) (q.derivative.eval 0) with h | h
    · refine ⟨Q, hQ, le_trans ?_ hq⟩
      nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h)]
    · refine ⟨P, hP, le_trans ?_ hp⟩
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]

noncomputable def mixedMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Bool → Finset ι → ℝ) (w : ℝ) : Poly :=
  C w * response (A false) (fun _ => X) +
  C (1-w) * response (A true) (fun _ => X)

private theorem diagonal_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Finset ι → ℝ) (z : Poly) :
    (response a (fun _ => X)).comp z = response a (fun _ => z) := by
  classical
  have xp (m : ℕ) : ((X : Poly)^m).comp z = z^m := by
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, Polynomial.mul_comp, ih]
  unfold response
  simp only [Finset.prod_const]
  generalize (Finset.univ : Finset (Finset ι)) = U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert t U ht ih =>
    simp only [Finset.sum_insert ht, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp, xp, ih]

-- Only the convex combination needs to fix the bias; neither individual
-- gate has to fix it. Both mixing probabilities may be irrational.
theorem deterministic_tree_of_mixed_fixed_point
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Bool → Finset ι → ℝ) (pin : Bool) (r w : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hfix : (mixedMap A w).eval (r * sign pin) = r * sign pin) (k : ℕ) :
    ∃ p : Poly, Tree A k p ∧
      (1-r) * ((mixedMap A w).derivative.eval (r * sign pin))^k ≤
        p.derivative.eval 0 := by
  let H := mixedMap A w
  let base : Poly := C r * C (sign pin) + C (1-r) * X
  have grow (t : ℕ) : ∃ z : Poly, Blend (Tree A t) z ∧
      z.eval 0 = r * sign pin ∧
      z.derivative.eval 0 = (1-r) * (H.derivative.eval (r * sign pin))^t := by
    induction t with
    | zero =>
      refine ⟨base, Blend.mix r hr hr' (Blend.atom (Tree.pin pin))
        (Blend.atom Tree.input), ?_, ?_⟩
      · simp [base]
      · simp [base, Polynomial.derivative_mul]
    | succ t ih =>
      obtain ⟨z, hz, he, hd⟩ := ih
      refine ⟨H.comp z, ?_, ?_, ?_⟩
      · change Blend _ ((mixedMap A w).comp z)
        simp only [mixedMap, Polynomial.add_comp, Polynomial.mul_comp,
          Polynomial.C_comp, diagonal_comp]
        exact Blend.mix w hw hw'
          (independent_children false (fun _ => z) (fun _ => hz))
          (independent_children true (fun _ => z) (fun _ => hz))
      · rw [Polynomial.eval_comp, he]
        exact hfix
      · rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp,
          he, hd, pow_succ] <;> ring
  obtain ⟨z, hz, _, hd⟩ := grow k
  obtain ⟨p, hp, hle⟩ := pick_slope hz
  exact ⟨p, hp, hd ▸ hle⟩

end AnnealedGate
```
