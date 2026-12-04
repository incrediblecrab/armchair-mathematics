REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The proposed repair is impossible, even without the grid or symmetry restrictions.** In a unit-edge regular tetrahedron, every nonnegative density with the same six edge X-rays as \(1_K+1_O\) has, in at least one of the three opposite-edge-midpoint directions, essential supremum of its Euclidean line integrals at least
\[
\sqrt2\,\frac{1685}{2336}>1=\operatorname{diam}(K).
\]
Thus a positive-measure set of parallel lines violates the cap. This excludes preserving the **full** six edge X-rays; it does not exclude other sharp-mass densities or give a cylinder counterexample.

**Exact separator.** Use \(y_i=12\lambda_i\), so \(\sum_i y_i=12\), and integrate in three independent \(y\)-coordinates. Define two symmetric continuous piecewise-affine functions by the integer node tables `edgeNode` and `midNode` in the Lean text below:

- \(e(x,y)\) is defined on \(x,y\ge0,\ x+y\le12\), cutting each unit square along its descending diagonal.
- \(m(x,y)\) is defined on \([0,6]^2\), cutting along the ascending diagonal. Its only nonzero nodes are \(m(5,5)=42,\ m(5,6)=m(6,5)=66,\ m(6,6)=114\). In particular \(m\ge0\).

Put \(s_j=\min(y_0+y_j,12-y_0-y_j)\) for \(j=1,2,3\). The pointwise certificate is
\[
\sum_{0\le i<j\le3} e(y_i,y_j)
\ \le\
\sum_{1\le j<k\le3}m(s_j,s_k). \tag{1}
\]
Here is why the finite Lean checks suffice for (1). Both sides are invariant under permuting the four coordinates: the three \(s_j\) correspond to the three partitions into complementary pairs. Both sides are affine on chambers cut by the integer levels of \(y_i,\ y_i+y_j,\ y_i-y_j\). For the midpoint terms the fold changes at \(y_0+y_j=6\). After fixing fold branches, an ascending-diagonal break \(s_j-s_k\in\mathbb Z\) is a difference-coordinate break: with opposite branches use \((y_0+y_j)+(y_0+y_k)-12=y_0-y_l\), where \(l\) is the remaining index. The simplex boundary is also among the cuts. Each closed chamber is a bounded polytope, so its affine inequality follows from its vertices. At a vertex three independent active normals determine the point. After eliminating \(y_3\) these normals are in `normals` up to sign, with integer right-hand sides. `simplex_vertex_grid` puts all four coordinates simultaneously on the thirds grid or the quarters grid. After permutation, `vertex_bound` checks (1) at every such point.

Now let \(f\ge0\) have the prescribed edge X-rays and multiply (1) by \(f\). For an edge term, holding two coordinates \(x,y\) fixed gives the prescribed fiber integral in \(y\)-parameter units
\[
\ell(x,y)=L+\mathbf1_{\max(x,y)\le6}\min(L,x+y),\qquad L=12-x-y .
\]
Indeed the other two coordinates sum to \(L\); restricting both to \([0,6]\) leaves length \(L\) if \(L\le6\), and \(12-L\) otherwise. Both \(e\) and \(\ell\) are affine on each open grid triangle; use the corresponding one-sided trace of \(\ell\) at the vertices. If their three values are \(a_i,b_i\), respectively, then 24 times the product integral on that triangle is \((\sum a_i)(\sum b_i)+\sum a_i b_i\), by the barycentric second moments. The checked sum gives \(\int e\ell=60660/24\) for each of the six terms.

For a midpoint term take, after permutation, \(b=y_0+y_2,\ c=y_0+y_3\). The fiber is
\[
(y_0,y_1,y_2,y_3)=(t,t+12-b-c,b-t,c-t),\quad
\max(0,b+c-12)\le t\le\min(b,c).
\]
The Jacobian in independent coordinates is one and \((b,c)\) ranges over \([0,12]^2\). Let \(C\) be the largest, over the three directions, of the essential suprema of \(\frac1{12}\int f\,dt\). Since \(m\ge0\), each midpoint term integrates to at most \(12C\) times the integral of the folded \(m\) over that square. Folding gives four copies of \([0,6]^2\); integrating the affine interpolant gives \(3504/6\) in total. Consequently (1) yields
\[
6\frac{60660}{24}\le 3(12C)\frac{3504}{6},
\qquad C\ge\frac{1685}{2336}>\frac1{\sqrt2}.
\]
In the unit-edge realization with vertices \(e_i/\sqrt2\) in \(\mathbb R^4\), the fiber above has Euclidean speed \(\sqrt2/12\) per unit \(t\). This gives the claimed physical bound. No permutation symmetry of \(f\) was used.

**Grid test and central chords.** On the requested \(j/16\) arrangement the exact optimum of the largest normalized midpoint X-ray is **\(7/8\)**, versus the required \(1/\sqrt2\). There were 140 symmetric cell values, 192 distinct edge constraints and 72 distinct midpoint tests. Turn 2 checked a rational primal with denominator 252 and a dual with denominator 35 by integer matrix multiplication. The dual midpoint weights were \(10/35,20/35,5/35\) at \((b,c)=(7,7),(7,8),(8,8)\) in \(16\lambda\) coordinates; the combined edge and midpoint coefficient rows agreed exactly, with zero residual. The edge tests retain the one-sided cell labels at projected triangle vertices. The midpoint break lines have \(b,c,b+c\), or \(b-c\) integral, so integer and half-integer chamber vertices suffice. Values on the original cell walls may be set to \(1_K+1_O\): this preserves the exceptional edge lines lying in a wall and does not change any midpoint integral. The other exactly checked optima were \(1\) for even \(N=4,\ldots,12\), \(44/49\) for \(N=14\), \(205/243\) for \(N=18\), and \(1631/1950\) for \(N=20\). Exact primal verification at \(N=24\) stopped on integer conversion overflow; no optimum is claimed there.

The proposed central-chord perturbation itself works. Center the tetrahedron at zero. For small nonzero edge-parallel displacements \(v_e\) and a small cube \(Q\), take \(F=\prod_e(I-\tau_{v_e})\mathbf1_Q\), \(\widetilde F(x)=F(-x)\), and \(H=F*\widetilde F\). The differences of points of \(\operatorname{supp}F\) lie inside \(O\) if the cube and shifts are small enough, so \(\operatorname{supp}H\subset O\). Projection along an edge kills its translation difference. In any non-edge direction \(u\), all six transverse shifts are nonzero. Each corresponding difference is injective on compactly supported \(L^1\) functions: a function invariant under a nonzero translation is invariant under an iterate displacing its support completely. Since \(X_u\mathbf1_Q\ne0\), this gives \(X_uF\ne0\). Fubini then gives \(X_uH(0)=\|X_uF\|_2^2>0\), while \(X_eH=0\) on every edge axis. Thus subtracting a sufficiently small positive multiple of the bounded \(H\) preserves nonnegativity and all six edge projections while strictly lowering all non-edge central chords. Inequality (1) explains why that improvement cannot extend to the required uniform midpoint cap.

**Lean scope.** The following finite vertex, determinant, quadrature-sum and strict-comparison lemmas compiled in turns 6–7. The chamber-extension and fiber-integration arguments above are informal, not Lean theorems about `Problem.P`.

```lean
namespace RepairDual

def edgeRows : List (List ℤ) :=
  [[16,8,24,-6,-78,-58,-45,-34,-16,-6,-16,-16,-16],
   [0,6,-4,-44,-13,0,0,10,0,0,0],
   [32,30,1,-16,-32,-22,-32,-32,-32],
   [57,28,-18,0,8,8,8],
   [78,132,130,148,172],
   [166,174,210],
   [278]]

def edgeNode (i j : ℕ) : ℤ :=
  (edgeRows.getD (min i j) []).getD (max i j - min i j) 0

def midNode (i j : ℕ) : ℤ :=
  if i = 5 ∧ j = 5 then 42
  else if min i j = 5 ∧ max i j = 6 then 66
  else if i = 6 ∧ j = 6 then 114 else 0

def interp (mainDiag : Bool) (node : ℕ → ℕ → ℤ) (q x y : ℕ) : ℤ :=
  let i := x / q
  let j := y / q
  let f := x % q
  let g := y % q
  let t := if mainDiag then min f g else f + g - q
  ((q + t - f - g : ℕ) : ℤ) * node i j +
    ((f - t : ℕ) : ℤ) * node (i+1) j +
    ((g - t : ℕ) : ℤ) * node i (j+1) +
    (t : ℤ) * node (i+1) (j+1)

def edgeSum (q a b c d : ℕ) : ℤ :=
  let e := interp false edgeNode q
  e a b + e a c + e a d + e b c + e b d + e c d

def midSum (q a b c d : ℕ) : ℤ :=
  let fold := fun t : ℕ => min t (12*q-t)
  let x := fold (a+b)
  let y := fold (a+c)
  let z := fold (a+d)
  let m := interp true midNode q
  m x y + m x z + m y z

def gridCheck (q : ℕ) : Bool :=
  let n := 12*q
  (List.range (n/4+1)).all fun a =>
    (List.range (n/3+1)).all fun b =>
      (List.range (n/2+1)).all fun c =>
        if a ≤ b ∧ b ≤ c ∧ a+b+c+c ≤ n then
          decide (edgeSum q a b c (n-a-b-c) ≤ midSum q a b c (n-a-b-c))
        else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : gridCheck 3 = true ∧ gridCheck 4 = true := by decide

theorem vertex_bound (q a b c d : ℕ) (hq : q = 3 ∨ q = 4)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hs : a+b+c+d = 12*q) :
    edgeSum q a b c d ≤ midSum q a b c d := by
  have h : gridCheck q = true := by
    rcases hq with rfl | rfl
    · exact checked.1
    · exact checked.2
  simp only [gridCheck, List.all_eq_true, List.mem_range] at h
  have hv := h a (by omega) b (by omega) c (by omega)
  have hc : a+b+c+c ≤ 12*q := by omega
  have hd : 12*q-a-b-c = d := by omega
  simpa [hab, hbc, hc, hd] using hv

def triangleProduct (a b c x y z : ℤ) : ℤ :=
  (a+b+c)*(x+y+z) + a*x+b*y+c*z

def edgeIntegral : ℤ :=
  ((List.range 12).map fun i =>
    ((List.range (12-i)).map fun j =>
      let ell := fun x y : ℕ =>
        let l := 12-x-y
        ((l + (if max i j < 6 then min l (x+y) else 0) : ℕ) : ℤ)
      let e := edgeNode
      triangleProduct (e i j) (e (i+1) j) (e i (j+1))
        (ell i j) (ell (i+1) j) (ell i (j+1)) +
      (if i+j < 11 then
        triangleProduct (e (i+1) (j+1)) (e (i+1) j) (e i (j+1))
          (ell (i+1) (j+1)) (ell (i+1) j) (ell i (j+1))
       else 0)).sum).sum

def midIntegral : ℤ :=
  ((List.range 6).map fun i =>
    ((List.range 6).map fun j =>
      4 * (2*midNode i j + midNode (i+1) j + midNode i (j+1) +
        2*midNode (i+1) (j+1))).sum).sum

theorem separator_integrals : edgeIntegral = 60660 ∧ midIntegral = 3504 := by decide

theorem separator_strict : 1 / Real.sqrt 2 < (1685 / 2336 : ℝ) := by
  have hp := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  rw [div_lt_iff₀ hp]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    mul_self_nonneg (Real.sqrt 2 - 2336/1685),
    mul_pos hp (by norm_num : (0 : ℝ) < 1)]

end RepairDual

namespace RepairArrangement

abbrev ZVec := Fin 3 → ℤ
abbrev RVec := Fin 3 → ℝ

def normals : List ZVec :=
  [![1,0,0], ![0,1,0], ![0,0,1], ![-1,-1,-1],
   ![1,1,0], ![1,-1,0], ![1,0,1], ![1,0,-1],
   ![0,-1,-1], ![2,1,1], ![0,1,1], ![0,1,-1],
   ![-1,0,-1], ![1,2,1], ![-1,-1,0], ![1,1,2]]

def crossI (a b : ZVec) : ZVec :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

def detI (a b c : ZVec) : ℤ :=
  a 0 * crossI b c 0 + a 1 * crossI b c 1 + a 2 * crossI b c 2

def evalN (a : ZVec) (x : RVec) : ℝ :=
  (a 0 : ℝ)*x 0 + (a 1 : ℝ)*x 1 + (a 2 : ℝ)*x 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem detCheck :
    (normals.all fun a => normals.all fun b => normals.all fun c =>
      decide (detI a b c = 0 ∨ detI a b c ∣ (3 : ℤ) ∨
        detI a b c ∣ (4 : ℤ))) = true := by decide

private theorem adjIdentity (a b c : ZVec) (x : RVec) (i : Fin 3) :
    (detI a b c : ℝ) * x i =
      (crossI b c i : ℝ) * evalN a x +
      (crossI c a i : ℝ) * evalN b x +
      (crossI a b i : ℝ) * evalN c x := by
  fin_cases i <;> simp [detI, crossI, evalN] <;> ring

theorem simplex_vertex_grid (a b c : ZVec) (ha : a ∈ normals)
    (hb : b ∈ normals) (hc : c ∈ normals) (hd : detI a b c ≠ 0)
    (x : RVec) (w : ℝ) (hs : x 0 + x 1 + x 2 + w = 12)
    (A B C : ℤ) (hA : evalN a x = A) (hB : evalN b x = B)
    (hC : evalN c x = C) :
    ∃ q : ℤ, (q = 3 ∨ q = 4) ∧
      (∀ i, ∃ z : ℤ, (q : ℝ) * x i = z) ∧
      ∃ z : ℤ, (q : ℝ) * w = z := by
  have ht := detCheck
  simp only [List.all_eq_true, decide_eq_true_eq] at ht
  have hdiv : ∃ q : ℤ, (q = 3 ∨ q = 4) ∧ detI a b c ∣ q := by
    rcases ht a ha b hb c hc with h | h | h
    · exact (hd h).elim
    · exact ⟨3, Or.inl rfl, h⟩
    · exact ⟨4, Or.inr rfl, h⟩
  obtain ⟨q, hq, k, hk⟩ := hdiv
  have hk' : (q : ℝ) = (detI a b c : ℝ) * k := by exact_mod_cast hk
  have whole (i : Fin 3) : ∃ z : ℤ, (q : ℝ) * x i = z := by
    refine ⟨k * (crossI b c i * A + crossI c a i * B + crossI a b i * C), ?_⟩
    calc
      (q : ℝ) * x i = (k : ℝ) * ((detI a b c : ℝ) * x i) := by rw [hk']; ring
      _ = _ := by rw [adjIdentity, hA, hB, hC] <;> push_cast <;> ring
  obtain ⟨n₀,h₀⟩ := whole 0
  obtain ⟨n₁,h₁⟩ := whole 1
  obtain ⟨n₂,h₂⟩ := whole 2
  refine ⟨q, hq, whole, 12*q-n₀-n₁-n₂, ?_⟩
  push_cast
  linear_combination (q : ℝ) * hs - h₀ - h₁ - h₂

end RepairArrangement
```
