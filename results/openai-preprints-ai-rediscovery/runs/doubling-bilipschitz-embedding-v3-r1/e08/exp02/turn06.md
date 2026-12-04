REPORT:

Neither `answer_P` nor `answer_notP` is proved. The routed-demand search gave an exact minimax value on the unit 3-cube and a necessary condition for a counterexample family: **at fixed doubling constant, if \(M\to0\), then almost all normalized demand mass must have cheap squared-step escape chains at both endpoints, at the demand’s own scale.** This rules out rectangular binary cubes even with arbitrary side lengths and deleted vertices. It does not rule out general Hilbert subsets.

**Exact cube certificate.** On \(X=\{0,1\}^3\) with Euclidean distance,
\[
\min_{\substack{w\ge0\\\sum_{x<y}w_{xy}d(x,y)=1}}
\ \max_{\operatorname{Lip}(g)\le1}\sum_{x<y}w_{xy}|g(x)-g(y)|
=\frac13+\frac{\sqrt2}{6}.
\]
Optimal weights are \(1/(12\sqrt2)\) on each of the twelve face diagonals and zero elsewhere.

For the upper bound, the diagonals form two disjoint \(K_4\)'s, one per vertex parity. Sort each \(K_4\) by \(g\), and orient its unit demands from high to low. The divergences in sorted order are \((-3,-1,1,3)\). Match the two positive vertices of each parity to the two negative vertices of the other parity, sending one unit per match. A matching using only cube sides always exists: between opposite parities the only forbidden side-neighbor is the antipode, so the forbidden edges in each \(2\times2\) matching problem are themselves a partial matching. What remains in each parity is two units from its maximum to its minimum, routable on one face diagonal. The flow has the original divergence, so its signed potential sum is the original absolute demand sum. Its cost before normalization is \(4+4\sqrt2\). Dividing by \(12\sqrt2\) gives the upper bound. Turn 2 also checked the flow divergences and costs for all \(24^2=576\) pairs of orders.

For the matching lower bound, take \(a_i=\sqrt i-\sqrt{i-1}\), \(1\le i\le3\), and \(g(x)=\sum_i a_i x_i\). It is 1-Lipschitz on \(X\): on a pair differing in \(j\) coordinates, the absolute increment is at most the sum of the \(j\) largest coefficients, namely \(\sqrt j\). Randomize \(g\) by uniform coordinate permutations and independent bit flips. The expected increment divided by distance, at Hamming lengths \(1,2,3\), respectively, is
\[
\frac1{\sqrt3},\qquad \frac{2a_1+a_2}{3\sqrt2}
=\frac13+\frac{\sqrt2}{6},\qquad \frac1{\sqrt3}.
\]
For length two the sign average of \(|\pm a_i\pm a_j|\) is \(\max(a_i,a_j)\); for length three it is \(a_1\) since \(a_1\ge a_2+a_3\). All three ratios are at least the claimed value. Averaging against any normalized weights therefore gives a single potential attaining at least that value. This improves on the square’s \(1/\sqrt2\), but is not a fixed-doubling recursion: the unit 3-cube itself has doubling constant exactly eight, as seen by taking \(\sqrt3<r<2\).

**Multiscale escape bound (mathematical proof; only the two gluing lemmas below are Lean-checked).** Let \(X\) be finite and \(b\)-doubling. Define
\[
q(x,z)=\min_{x=x_0,\ldots,x_m=z}\sum_{j<m}d(x_j,x_{j+1})^2,\qquad
R_h(x)=\min\left(1,\min_{d(x,z)\ge h/8}\frac{q(x,z)}{h^2}\right),
\]
with \(R_h(x)=1\) if the escape set is empty. The path minimum exists since cycles can be removed. For each positive-distance demand let \(h=h_{xy}\) be the dyadic scale satisfying \(h\le d(x,y)<2h\). Then
\[
\boxed{\displaystyle
\sum_{x<y}w_{xy}d(x,y)\max\{R_{h_{xy}}(x),R_{h_{xy}}(y)\}
\ \le\ 6b^6 M.}
\]

1. At each relevant scale take a maximal \(h/8\)-separated net. Color its sites so that distinct sites of the same color have distance at least \(3h\). Greedy coloring needs at most \(C=b^6\) colors: six halvings cover an open \(3h\)-ball by \(b^6\) balls of diameter less than \(h/8\), each containing at most one net site. Assign each \(x\) a site \(\nu(x)\) within \(h/8\).
2. For color \(i\), let \(B_i\) be the complement of the union of open \(h/4\)-balls around its sites. Put \(G_{h,i}(v)=\min(h,q(v,B_i)/h)\), taking the constant \(h\) if \(B_i\) is empty. Concatenating paths gives the triangle inequality for \(q\), and a single step gives \(q(u,v)\le d(u,v)^2\). Thus every increment of \(G_{h,i}\) is bounded in absolute value by \(\min(h,d(u,v)^2/h)\).
3. Orient each demand at its scale from the endpoint \(x\) with larger \(R_h\). For the color \(i\) of \(\nu(x)\), the other endpoint \(y\) lies in \(B_i\): its distance from \(\nu(x)\) is at least \(h-h/8\), and its distance from any other site of that color is at least \(3h-d(x,y)-h/8>7h/8\). Every \(z\in B_i\) satisfies \(d(x,z)\ge h/4-h/8=h/8\). Consequently \(G_{h,i}(y)=0\) and \(G_{h,i}(x)\ge hR_h(x)\). Summing over colors, then choosing one color per scale, captures at least \(1/C\) of the sum of these weighted gains.
4. Sign and sum the selected potentials, one sign per scale. Independent uniform signs give each demand expected absolute increment at least the absolute increment at its assigned scale: conditional on all other signs, \((|A+t|+|A-t|)/2\ge |t|\). Hence one sign choice attains the claimed aggregate gain. Every sign choice gives a 3-Lipschitz sum. Indeed, for \(d>0\) and dyadic \(H\le d<2H\), summing the increment bounds below and above \(H\) costs at most \(2H+d^2/H\le3d\), the last inequality being \((d-H)(d-2H)\le0\). Dividing the sum by three gives an admissible scalar potential. Finally \(h\ge d(x,y)/2\), giving the boxed bound.

In particular, for \(0<\delta<1\), normalized mass at most \(6b^6M/\delta\) can have \(\max(R_h(x),R_h(y))\ge\delta\). **At both endpoints of every remaining demand**, there is a chain escaping distance \(h/8\) with total squared-step cost less than \(\delta h^2\). This conclusion does not deteriorate with the number of occupied scales.

For any subset of a rectangular binary cube, \(d^2\) is a weighted Hamming metric, so it already satisfies the triangle inequality and \(q=d^2\), even after vertices are deleted. Thus \(R_h\ge1/64\) and \(M\ge1/(384b^6)\). This particular recursive search is dead at fixed \(b\). The converse filter fails: on \(\{0,1/N,\ldots,1\}\) with \(8\mid N\), the endpoint demand at \(h=1\) has escape cost at most \(1/(8N)\) at both ends, but the identity potential gives \(M=1\). No recursion converting cheap escape into a decreasing *upper* routing certificate was found.

**Lean status.** Turns 3 and 4 compiled the following text. Turn 5 did not compile: four `rw` calls in `route_cut_envelope` failed to match inside unreduced applications of `fun x => min (g x) (q x c / h)`. Exposing the two `min` expressions with `change` before rewriting is a candidate repair, not a checked one. Neither `route_cut_envelope` nor its dependent `route_colored_escape` is claimed as verified.

```lean
private noncomputable def routeBudget (d h : ℝ) : ℝ :=
  if h ≤ d then h else 3*d - 2*d^2/h

private theorem routeBudget_bounds {d h : ℝ} (hd : 0 ≤ d) (hh : 0 < h) :
    0 ≤ routeBudget d h ∧ routeBudget d h ≤ 3*d := by
  unfold routeBudget
  split_ifs with H
  · constructor <;> linarith
  · have A : 2*d^2/h ≤ 2*d := by
      apply (div_le_iff₀ hh).mpr
      nlinarith [mul_nonneg hd (sub_nonneg.mpr (le_of_not_ge H))]
    have B : 0 ≤ 2*d^2/h := by positivity
    constructor <;> linarith

private theorem routeBudget_step {d h : ℝ} (hd : 0 ≤ d) (hh : 0 < h) :
    min h (d^2/h) ≤ routeBudget d (2*h) - routeBudget d h := by
  by_cases H : 2*h ≤ d
  · have H' : h ≤ d := by linarith
    simp only [routeBudget, if_pos H, if_pos H']
    linarith [min_le_left h (d^2/h)]
  by_cases K : h ≤ d
  · simp only [routeBudget, if_neg H, if_pos K]
    apply (min_le_left h _).trans
    have Q := mul_nonneg (sub_nonneg.mpr K) (sub_nonneg.mpr (le_of_not_ge H))
    field_simp [ne_of_gt hh]
    nlinarith
  · simp only [routeBudget, if_neg H, if_neg K]
    apply (min_le_right h _).trans
    apply le_of_eq
    field_simp [ne_of_gt hh]
    <;> ring

theorem route_dyadic_scalar_glue {X : Type*} [PseudoMetricSpace X]
    (n : ℕ) (h : ℕ → ℝ) (hh : ∀ i, 0 < h i)
    (step : ∀ i, h (i+1) = 2*h i)
    (G : ℕ → X → ℝ)
    (osc : ∀ i < n, ∀ x y, |G i x - G i y| ≤ h i)
    (smooth : ∀ i < n, ∀ x y, |G i x - G i y| ≤ (dist x y)^2 / h i) :
    ∀ x y, |(∑ i ∈ Finset.range n, G i x) - (∑ i ∈ Finset.range n, G i y)|
      ≤ 3*dist x y := by
  intro x y
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  have aux (m : ℕ) (hm : m ≤ n) :
      |(∑ i ∈ Finset.range m, G i x) - (∑ i ∈ Finset.range m, G i y)| ≤
        routeBudget d (h m) - routeBudget d (h 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < n := by omega
      have A := ih hm'.le
      have B := (le_min (osc m hm' x y) (smooth m hm' x y)).trans
        (routeBudget_step hd (hh m))
      rw [← step] at B
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [show (∑ i ∈ Finset.range m, G i x) + G m x -
              ((∑ i ∈ Finset.range m, G i y) + G m y) =
            ((∑ i ∈ Finset.range m, G i x) - (∑ i ∈ Finset.range m, G i y)) +
              (G m x - G m y) by ring]
      exact (abs_add_le ..).trans (by linarith only [A, B])
  have A := aux n le_rfl
  have B := (routeBudget_bounds hd (hh n)).2
  have C := (routeBudget_bounds hd (hh 0)).1
  change _ ≤ 3*d
  linarith only [A, B, C]

theorem route_select_signs {I : Type*} (A : Finset I) (w : I → ℝ)
    (hw : ∀ j ∈ A, 0 ≤ w j) (v : ℕ → I → ℝ) (level : I → ℕ)
    (n : ℕ) (hn : ∀ j ∈ A, level j < n) :
    ∃ s : ℕ → ℝ, (∀ i, |s i| = 1) ∧
      (∑ j ∈ A, w j * |v (level j) j|) ≤
        ∑ j ∈ A, w j * |∑ i ∈ Finset.range n, s i * v i j| := by
  classical
  have two (x y : ℝ) : 2 * |x| ≤ |x+y| + |x-y| := by
    calc
      2 * |x| = |(x+y)+(x-y)| := by
        rw [show (x+y)+(x-y) = 2*x by ring, abs_mul]
        norm_num
      _ ≤ _ := abs_add_le ..
  let gain (m : ℕ) (j : I) (z : ℝ) :=
    if level j < m then |z| - |v (level j) j| else 0
  have pair (m : ℕ) (j : I) (z : ℝ) :
      2 * gain m j z ≤ gain (m+1) j (z+v m j) + gain (m+1) j (z-v m j) := by
    by_cases h : level j < m
    · have h' : level j < m+1 := by omega
      simp only [gain, if_pos h, if_pos h']
      linarith only [two z (v m j)]
    by_cases he : level j = m
    · simp [gain, he]
      have T := two (v m j) z
      rw [add_comm (v m j) z, abs_sub_comm (v m j) z] at T
      linarith only [T]
    · have h' : ¬level j < m+1 := by omega
      simp [gain, h, h']
  let vec (m : ℕ) (s : ℕ → ℝ) (j : I) := ∑ i ∈ Finset.range m, s i * v i j
  let score (m : ℕ) (u : I → ℝ) := ∑ j ∈ A, w j * gain m j (u j)
  have pick (m : ℕ) : ∃ s : ℕ → ℝ, (∀ i, |s i| = 1) ∧ 0 ≤ score m (vec m s) := by
    induction m with
    | zero => exact ⟨fun _ => 1, by simp, by simp [score, gain]⟩
    | succ m ih =>
      obtain ⟨s, hs, hscore⟩ := ih
      let u := vec m s
      have total : 2 * score m u ≤
          score (m+1) (fun j => u j + v m j) + score (m+1) (fun j => u j - v m j) := by
        unfold score
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j hj
        have J := mul_le_mul_of_nonneg_left (pair m j (u j)) (hw j hj)
        linarith only [J]
      have upd (t : ℝ) (ht : |t| = 1)
          (H : 0 ≤ score (m+1) (fun j => u j + t * v m j)) :
          ∃ s' : ℕ → ℝ, (∀ i, |s' i| = 1) ∧ 0 ≤ score (m+1) (vec (m+1) s') := by
        let s' (i : ℕ) := if i = m then t else s i
        refine ⟨s', fun i => by by_cases h : i = m <;> simp [s', h, ht, hs], ?_⟩
        have eqv : vec (m+1) s' = fun j => u j + t * v m j := by
          funext j
          simp only [vec, Finset.sum_range_succ, s', if_pos rfl]
          apply congrArg (· + t * v m j)
          apply Finset.sum_congr rfl
          intro i hi
          simp [ne_of_lt (Finset.mem_range.mp hi)]
        rwa [eqv]
      change 0 ≤ score m u at hscore
      by_cases hp : 0 ≤ score (m+1) (fun j => u j + v m j)
      · apply upd 1 (by norm_num)
        simpa using hp
      · apply upd (-1) (by norm_num)
        simp only [neg_one_mul, ← sub_eq_add_neg]
        linarith only [hp, total, hscore]
  obtain ⟨s, hs, H⟩ := pick n
  refine ⟨s, hs, ?_⟩
  have eqs : score n (vec n s) =
      (∑ j ∈ A, w j * |vec n s j|) - ∑ j ∈ A, w j * |v (level j) j| := by
    unfold score
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp [gain, hn j hj, mul_sub]
  rw [eqs] at H
  exact sub_nonneg.mp H
```
