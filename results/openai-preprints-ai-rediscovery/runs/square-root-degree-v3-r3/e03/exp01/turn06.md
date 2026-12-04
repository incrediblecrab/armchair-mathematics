REPORT:

Neither `answer_P` nor `answer_notP` was proved. The one-sided decision-tree inequality **did compile in Lean**. The exact minimum charge of the six-bit cubic in the stated orientation is **\(61/16\)**, strengthening the previous lower bound \(79/24\).

There is also a general obstruction to the proposed amortization: **a nonnegative potential depending only on degree and monotonically on the number of surviving top-degree monomials cannot pay for charged queries with an \(O(d\,\mathrm{polylog}\,d)\) budget.** Such a potential must be \(\Omega(d^{\log_3 6})\) on a family of composed cubics. This is a lower bound on the **potential**, not on the actual minimum charge \(K\). The distinction is why it does not decide \(P\).

**Exact charge computation.** Encode a truth table by the bits at which the output is negative. If \(t_0,t_1\) are the two restrictions at a coordinate, its singleton coefficient is positive exactly when \(\operatorname{popcount}(t_1)>\operatorname{popcount}(t_0)\). Thus \(C(t)=2^nK(t)\) is computed in integers by minimizing
\[
2^n\mathbf1_{\operatorname{popcount}(t_1)>\operatorname{popcount}(t_0)}
  +C(t_0)+C(t_1)
\]
over relevant coordinates, with zero cost for constants. An irrelevant coordinate need not be queried: its two restrictions are identical, so choosing the better subtree instead cannot increase charge.

For all 65,536 four-bit tables, the exact maxima were:

| Degree | Number of top monomials, in order | Maximum \(K\), in the same order |
|---:|---|---|
| 0 | 1 | 0 |
| 1 | 1 | 1 |
| 2 | 1, 2, 3, 4 | \(3/2,\ 1,\ 3/4,\ 1/2\) |
| 3 | 1, 2, 3, 4 | \(5/2,\ 5/2,\ 7/4,\ 11/4\) |
| 4 | 1 | \(25/8\) |

For the six-bit cubic, table `0x7ff8eca8eac8e001`, the 64 input-sign orientations gave the following charge–multiplicity pairs:
\[
(3/16,1),\ (3/8,6),\ (3/4,15),\ (9/8,10),\
(5/4,10),\ (29/16,15),\ (45/16,6),\ (61/16,1).
\]
The stated orientation is the unique maximizer. After querying its first coordinate both children have \(K=45/16\); querying the next coordinate gives charges \(9/8\) and \(5/2\), in opposite orders for the two children. Its singleton sum is still only \(3/2<\sqrt3\).

**Why the top-monomial potential fails in all degrees.** Precisely, suppose \(V(d,m)\ge0\) is nondecreasing in \(m\) at fixed \(d\), where \(m\) counts nonzero degree-\(d\) monomials. Write \(V(f)=V(d(f),m(f))\). Suppose every nonconstant \(f\) admits a relevant query \(i\) such that
\[
 V(f)\ \ge\ \mathbf1_{\widehat f(\{i\})>0}
           +\tfrac12\bigl(V(f_{i,+})+V(f_{i,-})\bigr).
\]
The following proof of the obstruction is mathematical, not Lean-verified.

1. Use two bottom gates: three-bit majority, with one top monomial, and the six-bit cubic, with ten. Both are odd of degree three and have strictly positive singleton coefficients. Above them put \(h\) layers of the six-bit cubic on disjoint blocks. There are \(N=6^h\) bottom gates. Construct \(F_{h,j}\), \(0\le j\le N\), with \(j\) cubic bottom gates and the rest majorities: if \(j=6u+r\), give the first \(r\) children \(u+1\) cubic bottom gates each and the others \(u\). Every resulting function has degree \(d=3^{h+1}\) and all its singleton coefficients are positive. Indeed, oddness gives zero child means, so a leaf singleton coefficient is the product of singleton coefficients along its path. A top monomial is uniquely a choice of an outer top triple and a child top monomial in each of its three blocks. These choices do not cancel because their supports distinguish them.
2. Write \(M_{h,j}\) for the top count. Given child counts \(w_i\), the parent count is \(H(w)=\sum_{B\in\mathcal B}\prod_{i\in B}w_i\), for the ten triples in the question’s notes. Normalize the smallest child count to 1; this does not change any monomial share. Write \(H=U+w_i W\), separating triples avoiding and containing \(i\). For all other weights at least 1, **\(W\le U\)**. To see it, substitute \(w_k=1+z_k\) for \(k\ne i\). The coefficient indexed by \(A\subseteq[6]\setminus\{i\}\) counts triples containing \(A\), separated according to whether they avoid or contain \(i\). For \(A=\varnothing\) the counts are \(5,5\); for a singleton they are \(3,2\); for a pair there are two triples total and at most one contains \(i\); for \(|A|\ge3\) none contains both \(A\) and \(i\). Thus the inequality holds coefficientwise.
3. Consecutive \(M_{h,j}\) are increasing, with ratio at most \(q_h=1+9/2^h\). At height zero the ratio is 10. Each subsequent step upgrades one minimum-weight child from 1 to some \(q\le q_{h-1}\) in normalized units. Its old share is \(W/(U+W)\le1/2\), so the parent count is multiplied by at most \(1+(q-1)/2\). Also, the fraction of parent top monomials hit by any particular leaf coordinate is at most \(\delta_h=10/(2^h+9)\). At height zero the bound is 1. At the next height, each normalized child weight is at most \(q_{h-1}\); its share \(w_iW/(U+w_iW)\) is at most \(q_{h-1}/(1+q_{h-1})\). Within that share the coordinate hits at most a \(\delta_{h-1}\) fraction. Multiplication gives exactly the asserted bound.
4. Fix \(h\ge1\), put \(s=2^h\), and set \(x_j=\log(M_{h,j}/M_{h,0})\), \(V_j=V(F_{h,j})\). Every possible first query costs one. In either restriction, every top monomial avoiding the queried coordinate survives unchanged: a change to its coefficient would require a degree-\((d+1)\) monomial before restriction. Hence at least \((1-\delta_h)M_{h,j}>0\) top monomials survive and the degree remains \(d\). Set
\[
 a=\log(1+9/s),\qquad b=-\log(1-\delta_h)=\log(1+10/(s-1)).
\]
Then \(x_{j+1}-x_j\le a\), \(V_j\ge1\), and \(V_j\ge1+V_i\) whenever \(i<j\) and \(x_i+b\le x_j\), by monotonicity of the potential in the surviving count.
5. Induction now gives \(x_j\le(a+b)V_j\). If \(x_j\le a+b\), use \(V_j\ge1\). Otherwise take the last \(i<j\) with \(x_i\le x_j-b\); it exists since \(x_0=0\). Then \(x_j-b<x_{i+1}\le x_i+a\), and the claim follows from \(V_j\ge1+V_i\). At the two homogeneous endpoints the top-count ratio is \(10^{3^h}\): it starts at 10 and is cubed at each layer since \(H(w,\ldots,w)=10w^3\). Finally,
\[
 a+b\le 9/s+10/(s-1)\le29/s,\qquad
 V_N\ge\frac{\log 10}{29}\,6^h .
\]
Since \(d=3^{h+1}\), this precludes \(V=O(d\log^c(d+2))\) for every fixed \(c\).

The exact integer computation, using actual counts and maximum coordinate hits rather than their estimates, forced endpoint potential lower bounds \(7,37,217,1297,7777,46657\) for \(h=1,\ldots,6\). The turn-5 attempt to formalize the general obstruction did **not** compile: `positivity` failed on the normalized polynomial goals, the strong induction used the wrong case label, and the last `linarith` did not combine the divisions by \(s\). No Lean theorem about that obstruction is claimed.

**Verified Lean result.** The full turn-3 block compiled without `sorry`; its reusable text is below. `ctMass` weights each query by its reach probability, `ct_identities` proves both telescoping identities, and `ct_budget_suffices` proves that a linear bound on the actual charge implies \(P\). No hypothesis supplying that bound was proved. A charge argument using more information than the top count remains open.

```lean
noncomputable section
open Classical

def ctChild {ι : Type*} (f : Cube ι → ℝ) (i : ι) (b : Bool) : Cube ι → ℝ :=
  fun x => f (Function.update x i b)

private def ctFlip {ι : Type*} (i : ι) : Cube ι ≃ Cube ι where
  toFun x := Function.update x i (!(x i))
  invFun x := Function.update x i (!(x i))
  left_inv x := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  right_inv x := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]

theorem ct_average_split {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    2 * average f = average (ctChild f i false) + average (ctChild f i true) := by
  have pair (x : Cube ι) :
      f x + f (ctFlip i x) = ctChild f i false x + ctChild f i true x := by
    have hu : Function.update x i (x i) = x := by
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [Function.update_of_ne h]
    cases hb : x i <;> simp only [hb] at hu <;>
      simp [ctChild, ctFlip, hb, hu, add_comm]
  have hsum : (∑ x, f x) + (∑ x, f x) =
      (∑ x, ctChild f i false x) + (∑ x, ctChild f i true x) := by
    calc
      _ = (∑ x, f x) + ∑ x, f (ctFlip i x) := by rw [Equiv.sum_comp]
      _ = _ := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => pair x
  unfold average
  rw [← mul_add, ← hsum]
  ring

private theorem ct_avg_neg {α : Type*} [Fintype α] (f : α → ℝ) :
    average (fun x => -f x) = -average f := by
  simp [average, Finset.sum_neg_distrib]

private theorem ct_single {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    fourierCoeff f {i} = average (fun x => f x * sign (x i)) := by
  simp [fourierCoeff, character]

theorem ct_mean_diff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    2 * fourierCoeff f {i} = average (ctChild f i false) - average (ctChild f i true) := by
  rw [ct_single, ct_average_split _ i]
  change average (fun x => f (Function.update x i false) * sign (Function.update x i false i)) +
      average (fun x => f (Function.update x i true) * sign (Function.update x i true i)) =
    average (fun x => f (Function.update x i false)) -
      average (fun x => f (Function.update x i true))
  simp [sign, ct_avg_neg, sub_eq_add_neg]

private theorem ct_fixed_zero {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (i : ι) (b : Bool) : fourierCoeff (ctChild f i b) {i} = 0 := by
  have h := ct_mean_diff (ctChild f i b) i
  change 2 * fourierCoeff (ctChild f i b) {i} =
    average (fun x => f (Function.update (Function.update x i false) i b)) -
    average (fun x => f (Function.update (Function.update x i true) i b)) at h
  simp only [Function.update_idem, sub_self] at h
  linarith

theorem ct_L_split {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    2 * singletonSum f = 2 * fourierCoeff f {i} +
      singletonSum (ctChild f i false) + singletonSum (ctChild f i true) := by
  have term (j : ι) : 2 * fourierCoeff f {j} =
      (if j = i then 2 * fourierCoeff f {i} else 0) +
      fourierCoeff (ctChild f i false) {j} + fourierCoeff (ctChild f i true) {j} := by
    by_cases h : j = i
    · subst j
      simp [ct_fixed_zero]
    · simp only [if_neg h, zero_add, ct_single]
      rw [ct_average_split _ i]
      change average (fun x => f (Function.update x i false) * sign (Function.update x i false j)) +
          average (fun x => f (Function.update x i true) * sign (Function.update x i true j)) =
        average (fun x => f (Function.update x i false) * sign (x j)) +
          average (fun x => f (Function.update x i true) * sign (x j))
      simp only [Function.update_of_ne h]
  unfold singletonSum
  calc
    _ = ∑ j : ι, 2 * fourierCoeff f {j} := by rw [Finset.mul_sum]
    _ = ∑ j : ι, ((if j = i then 2 * fourierCoeff f {i} else 0) +
          fourierCoeff (ctChild f i false) {j} + fourierCoeff (ctChild f i true) {j}) :=
      Finset.sum_congr rfl fun j _ => term j
    _ = _ := by simp [Finset.sum_add_distrib]

def ctVar {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  average (fun x => (f x)^2) - (average f)^2

theorem ct_V_split {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    2 * ctVar f = 2 * (fourierCoeff f {i})^2 +
      ctVar (ctChild f i false) + ctVar (ctChild f i true) := by
  have h := ct_average_split f i
  have a := ct_mean_diff f i
  have s := ct_average_split (fun x => (f x)^2) i
  change 2 * average (fun x => (f x)^2) =
    average (fun x => (ctChild f i false x)^2) +
    average (fun x => (ctChild f i true x)^2) at s
  unfold ctVar
  linear_combination s -
    (average f + (average (ctChild f i false) + average (ctChild f i true)) / 2) * h -
    (fourierCoeff f {i} + (average (ctChild f i false) - average (ctChild f i true)) / 2) * a

inductive ctTree (ι : Type*) where
  | leaf
  | node (i : ι) (lo hi : ctTree ι)

def ctExact {ι : Type*} : ctTree ι → (Cube ι → ℝ) → Prop
  | .leaf, f => ∃ c : ℝ, f = fun _ => c
  | .node i l r, f => ctExact l (ctChild f i false) ∧ ctExact r (ctChild f i true)

def ctMass {ι : Type*} [Fintype ι] (w : ℝ → ℝ) : ctTree ι → (Cube ι → ℝ) → ℝ
  | .leaf, _ => 0
  | .node i l r, f => w (fourierCoeff f {i}) +
      (ctMass w l (ctChild f i false) + ctMass w r (ctChild f i true)) / 2

def ctCharge {ι : Type*} [Fintype ι] (t : ctTree ι) (f : Cube ι → ℝ) : ℝ :=
  ctMass (fun a => if 0 < a then 1 else 0) t f

private theorem ct_avg_const {ι : Type*} [Fintype ι] (c : ℝ) :
    average (fun _ : Cube ι => c) = c := by
  have hn : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
  simp [average, nsmul_eq_mul, ← mul_assoc, hn]

theorem ct_identities {ι : Type*} [Fintype ι] (t : ctTree ι) (f : Cube ι → ℝ)
    (he : ctExact t f) :
    singletonSum f = ctMass id t f ∧ ctVar f = ctMass (fun a => a^2) t f := by
  induction t generalizing f with
  | leaf =>
    rcases he with ⟨c, rfl⟩
    constructor
    · change ∑ i : ι, fourierCoeff (fun _ : Cube ι => c) {i} = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      have h := ct_mean_diff (fun _ : Cube ι => c) i
      change 2 * fourierCoeff (fun _ : Cube ι => c) {i} =
        average (fun _ : Cube ι => c) - average (fun _ : Cube ι => c) at h
      linarith only [h]
    · change average (fun _ : Cube ι => c^2) - (average (fun _ : Cube ι => c))^2 = 0
      rw [ct_avg_const, ct_avg_const, sub_self]
  | node i l r il ir =>
    obtain ⟨ll, vl⟩ := il (ctChild f i false) he.1
    obtain ⟨lr, vr⟩ := ir (ctChild f i true) he.2
    constructor
    · simp only [ctMass, id_eq, ← ll, ← lr]
      linarith only [ct_L_split f i]
    · simp only [ctMass, ← vl, ← vr]
      linarith only [ct_V_split f i]

private theorem ct_mass_nonneg {ι : Type*} [Fintype ι] (w : ℝ → ℝ)
    (hw : ∀ a, 0 ≤ w a) (t : ctTree ι) (f : Cube ι → ℝ) : 0 ≤ ctMass w t f := by
  induction t generalizing f with
  | leaf => exact le_rfl
  | node i l r il ir =>
    exact add_nonneg (hw _) (div_nonneg (add_nonneg (il _) (ir _)) (by norm_num))

private theorem ct_charge_nonneg {ι : Type*} [Fintype ι] (t : ctTree ι) (f : Cube ι → ℝ) :
    0 ≤ ctCharge t f := by
  apply ct_mass_nonneg
  intro a
  split_ifs <;> norm_num

private theorem ct_weight_bound {ι : Type*} [Fintype ι] (s : ℝ) (hs : 0 ≤ s)
    (t : ctTree ι) (f : Cube ι → ℝ) :
    2*s*ctMass id t f ≤ s^2*ctMass (fun a => if 0 < a then 1 else 0) t f +
      ctMass (fun a => a^2) t f := by
  induction t generalizing f with
  | leaf => simp [ctMass]
  | node i l r il ir =>
    have root (a : ℝ) : 2*s*a ≤ s^2*(if 0 < a then (1 : ℝ) else 0) + a^2 := by
      split_ifs with h
      · nlinarith only [sq_nonneg (s-a)]
      · have hn := mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_gt h)
        nlinarith only [hn, sq_nonneg a]
    simp only [ctMass, id_eq]
    linarith only [root (fourierCoeff f {i}), il (ctChild f i false), ir (ctChild f i true)]

private theorem ct_cauchy {x k v : ℝ} (hk : 0 ≤ k) (hv : 0 ≤ v)
    (h : ∀ s : ℝ, 0 ≤ s → 2*s*x ≤ s^2*k + v) : x ≤ Real.sqrt (k*v) := by
  by_cases hx : 0 < x
  · rcases eq_or_lt_of_le hk with hk0 | hkp
    · have h' := h ((v+1)/(2*x)) (by positivity)
      rw [← hk0, mul_zero, zero_add] at h'
      have he : 2*((v+1)/(2*x))*x = v+1 := by field_simp [ne_of_gt hx] <;> ring
      linarith only [he, h']
    · have h' := h (x/k) (by positivity)
      have hsq : x^2 ≤ k*v := calc
        x^2 = (2*(x/k)*x - (x/k)^2*k)*k := by field_simp [ne_of_gt hkp] <;> ring
        _ ≤ v*k := mul_le_mul_of_nonneg_right (by linarith only [h']) hk
        _ = k*v := mul_comm _ _
      by_contra! hn
      have hm := mul_self_lt_mul_self (Real.sqrt_nonneg (k*v)) hn
      nlinarith only [hm, Real.sq_sqrt (mul_nonneg hk hv), hsq]
  · exact le_trans (le_of_not_gt hx) (Real.sqrt_nonneg _)

theorem ct_tree_bound {ι : Type*} [Fintype ι] (t : ctTree ι) (f : Cube ι → ℝ)
    (he : ctExact t f) : singletonSum f ≤ Real.sqrt (ctCharge t f * ctVar f) := by
  obtain ⟨hl, hv⟩ := ct_identities t f he
  rw [hl, hv]
  exact ct_cauchy (ct_charge_nonneg t f) (ct_mass_nonneg _ (fun a => sq_nonneg a) t f)
    (fun s hs => ct_weight_bound s hs t f)

private theorem ct_bool_var {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hb : IsBoolean f) : ctVar f ≤ 1 := by
  have e : (fun x => (f x)^2) = fun _ => (1 : ℝ) := by
    funext x
    rcases hb x with h | h <;> rw [h] <;> norm_num
  rw [ctVar, e, ct_avg_const]
  linarith only [sq_nonneg (average f)]

theorem ct_budget_suffices (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
      ∃ t : ctTree (Fin n), ctExact t f ∧ ctCharge t f ≤ A * (fourierDegree f : ℝ)) :
    P := by
  refine ⟨Real.sqrt A, ?_⟩
  intro n f hb
  obtain ⟨t, ht, hc⟩ := h n f hb
  calc
    singletonSum f ≤ Real.sqrt (ctCharge t f * ctVar f) := ct_tree_bound t f ht
    _ ≤ Real.sqrt (A * (fourierDegree f : ℝ)) := by
      apply Real.sqrt_le_sqrt
      calc
        ctCharge t f * ctVar f ≤ ctCharge t f * 1 :=
          mul_le_mul_of_nonneg_left (ct_bool_var f hb) (ct_charge_nonneg t f)
        _ ≤ A * (fourierDegree f : ℝ) := by simpa using hc
    _ = _ := Real.sqrt_mul hA _

end
```
