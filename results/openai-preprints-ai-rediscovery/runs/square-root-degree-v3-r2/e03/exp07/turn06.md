REPORT:

The nine-bit direction \((2,2,2,2,1,1,1,1,1)\) is ruled out. For every \(f:\{-1,1\}^9\to[-1,1]\), if \(\widehat f(S)=0\) whenever \(S\) has cost \(4|S\cap H|+|S\cap J|>d\), then
\[
\bigl|\mathbb E[fL]\bigr|\le\sqrt d.
\]
Here \(H\) and \(J\) are the four heavy and five light coordinates. This excludes every Boolean repair, without assuming balance or symmetry. **Neither `answer_P` nor `answer_notP` was proved.** The finite layer certificate compiled in Lean; the bridge from `Problem.fourierCoeff` to that certificate is justified below but did not compile in the final Lean attempt.

**Exact repair calculation.** The unrestricted numerator is \(\sum_x|L(x)|=1912\), so \(\mathbb E|L|=239/64<\sqrt{14}\). For \(d\le13\), every mask containing all four heavy coordinates is forbidden. Consequently the four-heavy parity sum must vanish on each fixed light face: its Walsh coefficients as a function of the light bits all vanish. For \(m=\operatorname{sign}(L)\), those parity sums, indexed by the number \(j=0,\ldots,5\) of negative light bits, are \((-2,6,6,-6,-6,2)\). A flip changes a face sum by \(2\) in absolute value, so at least
\[
1+5\cdot3+10\cdot3+10\cdot3+5\cdot3+1=92
\]
flips are necessary. Since \(|L|\ge1\), this gives \(512\,\mathbb E[fL]=1912-2W\le1728\), enough for \(d=12,13\).

**Certificate covering the remaining caps.** Index a layer by \(c=(h,j)\), the numbers of negative heavy and light bits. Write \(M_c=\binom4h\binom5j\), \(L_c=13-4h-2j\), and let \(g_c\) be the mean of \(f\) on the layer. Then \(|g_c|\le1\) and \(512\,\mathbb E[fL]=\sum_c M_cg_cL_c\). Define
\[
K(n,k,h)=\sum_{i=0}^k(-1)^i\binom hi\binom{n-h}{k-i},
\qquad \Phi_{k,l}(c)=K(4,k,h)K(5,l,j).
\]
At every point of layer \(c\), the sum of the characters over masks with \(k\) heavy and \(l\) light coordinates is \(\Phi_{k,l}(c)\): choose \(i\) negative coordinates in each character sum and count its sign. Thus \(\sum_cM_cg_c\Phi_{k,l}(c)\) is exactly \(512\) times the sum of those Fourier coefficients. It vanishes when \(4k+l>d\), even if \(f\) is asymmetric.

For each cap the Lean certificate below supplies integer multipliers \(a_{k,l}\) supported only on forbidden masks. With \(R_c=60L_c-\sum a_{k,l}\Phi_{k,l}(c)\), this gives
\[
60\left|\sum_cM_cg_cL_c\right|
=\left|\sum_c M_cg_cR_c\right|
\le\sum_c|M_cR_c|
\le 30720\sqrt d .
\]
The last comparison is checked by squaring in \(\mathbb Z\) for all \(d=0,\ldots,21\), covering every possible support cost.

The exact LP computation also gave these **sharp bounded-real maxima** of \(512\,\mathbb E[fL]\). Rational feasible primal and dual values were checked to agree; these are not assertions of Boolean attainability. The layer relaxation is exact for bounded-real functions because a feasible layer array defines a layer-constant function: coefficients of a given mask type are then equal, so a zero type sum forces each coefficient to vanish.

| \(d\) | 0 | 1–2 | 3 | 4–5 | 6–7 | 8 | 9–10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | 0 | 512 | 768 | 1024 | \(3520/3\) | 1280 | 1408 | \(4480/3\) | \(4672/3\) | \(4688/3\) | 1648 |

Enumerating the \(2^{16}\) Boolean tables on a heavy face and checking rational dual inequalities on their Walsh profiles further lowered the Boolean upper bounds to \(1376\) for \(d=9,10\) and \(1440\) for \(d=11\). Thus \(W\ge268\) and \(W\ge236\), respectively. No 512-variable integer optimization was needed.

**Lean status.** The following layer result compiled with exit 0 and no `sorry` (one unused simp-argument warning). The later direct cube proof failed on recursion depth in a cardinality computation, a heartbeat timeout in `coeff_sum`, and an undistributed subtraction in the residual identity. I do not count that direct theorem as verified.

```lean
abbrev RepairCell := Fin 5 × Fin 6

def repairK (n k h : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k+1), (-1 : ℤ)^i * (Nat.choose h i : ℤ) *
    (Nat.choose (n-h) (k-i) : ℤ)

def repairPhi (p c : RepairCell) : ℤ :=
  repairK 4 p.1 c.1 * repairK 5 p.2 c.2

def repairMass (c : RepairCell) : ℤ :=
  (Nat.choose 4 c.1 : ℤ) * (Nat.choose 5 c.2 : ℤ)

def repairL (c : RepairCell) : ℤ :=
  13 - 4 * (c.1.val : ℤ) - 2 * (c.2.val : ℤ)

def repairRows (d : ℕ) : Finset (RepairCell × ℤ) :=
  if d = 0 then {((1,0),120), ((0,1),60)}
  else if d ≤ 2 then {((0,3),-60), ((0,5),-60), ((1,0),120)}
  else if d = 3 then {((0,5),60), ((1,0),120)}
  else if d ≤ 5 then {((1,2),-30), ((2,1),-60), ((3,0),-120),
                      ((3,2),-30), ((4,1),-60)}
  else if d ≤ 7 then {((1,4),20), ((2,1),-60), ((3,0),-120),
                      ((3,4),20), ((4,1),-60)}
  else if d ≤ 10 then {((2,3),10), ((2,5),-40), ((3,0),-45),
                       ((3,2),25), ((3,4),-25), ((4,1),40), ((4,5),-100)}
  else if d ≤ 13 then {((3,2),18), ((3,4),-8), ((4,1),55),
                       ((4,3),-5), ((4,5),-5)}
  else ∅

def repairResidual (d : ℕ) (c : RepairCell) : ℤ :=
  60 * repairL c - ∑ q ∈ repairRows d, q.2 * repairPhi q.1 c

def repairBound (d : ℕ) : ℤ :=
  ∑ c : RepairCell, |repairMass c * repairResidual d c|

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem repair_check : ∀ d : Fin 22,
    (∀ q ∈ repairRows d.val, d.val < 4*q.1.1.val + q.1.2.val) ∧
    repairBound d.val ^ 2 ≤ (30720 : ℤ)^2 * (d.val : ℤ) := by
  decide

theorem repair_layer_bound (d : Fin 22) (g : RepairCell → ℝ)
    (hg : ∀ c, |g c| ≤ 1)
    (hz : ∀ p : RepairCell, d.val < 4*p.1.val + p.2.val →
      ∑ c : RepairCell, g c * (repairMass c : ℝ) * (repairPhi p c : ℝ) = 0) :
    (∑ c : RepairCell, g c * (repairMass c : ℝ) * (repairL c : ℝ)) ≤
      512 * Real.sqrt (d.val : ℝ) := by
  have hz' : (∑ c : RepairCell, ∑ q ∈ repairRows d.val,
      (q.2 : ℝ) * (g c * (repairMass c : ℝ) * (repairPhi q.1 c : ℝ))) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro q hq
    rw [← Finset.mul_sum, hz q.1 ((repair_check d).1 q hq), mul_zero]
  have heq : (∑ c : RepairCell, g c * (repairMass c : ℝ) *
      (repairResidual d.val c : ℝ)) =
      60 * ∑ c : RepairCell, g c * (repairMass c : ℝ) * (repairL c : ℝ) := by
    calc
      _ = ∑ c : RepairCell, ((60 : ℝ) * (g c * (repairMass c : ℝ) *
            (repairL c : ℝ)) - ∑ q ∈ repairRows d.val, (q.2 : ℝ) *
            (g c * (repairMass c : ℝ) * (repairPhi q.1 c : ℝ))) := by
              apply Finset.sum_congr rfl
              intro c _
              simp [repairResidual, mul_sub, Finset.mul_sum, Finset.sum_mul,
                mul_comm, mul_left_comm, mul_assoc]
      _ = _ := by rw [Finset.sum_sub_distrib, hz', sub_zero, Finset.mul_sum]
  have hu : (∑ c : RepairCell, g c * (repairMass c : ℝ) *
      (repairResidual d.val c : ℝ)) ≤ (repairBound d.val : ℝ) := by
    calc
      _ ≤ ∑ c : RepairCell, |((repairMass c * repairResidual d.val c : ℤ) : ℝ)| := by
        apply Finset.sum_le_sum
        intro c _
        rw [Int.cast_mul, mul_assoc]
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          simpa using mul_le_mul_of_nonneg_right (hg c)
            (abs_nonneg ((repairMass c : ℝ) * (repairResidual d.val c : ℝ))))
      _ = _ := by simp [repairBound]
  have hsq : (repairBound d.val : ℝ)^2 ≤ (30720 : ℝ)^2 * (d.val : ℝ) := by
    exact_mod_cast (repair_check d).2
  have hb : (repairBound d.val : ℝ) ≤ 30720 * Real.sqrt (d.val : ℝ) := by
    by_contra! h
    have hlt := mul_self_lt_mul_self
      (show 0 ≤ 30720 * Real.sqrt (d.val : ℝ) by positivity) h
    nlinarith only [hsq, hlt, Real.sq_sqrt (Nat.cast_nonneg d.val : (0:ℝ) ≤ d.val)]
  linarith only [heq, hu, hb]
```
