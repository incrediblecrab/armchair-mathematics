REPORT: Neither `answer_P` nor `answer_notP` was proved. The exact computation excludes the proposed strict growth gap for **every pair of stationary gates with at most eight inputs per gate**. This is a finite exclusion, not a Lean proof of the original proposition.

**The obstruction.** Let \(g_i\) be the partial derivative of a gate’s multilinear mean response at the prescribed input means. Write \(A=\sum_{\text{fair }i}|g_i|\), \(B=\sum_{\text{biased }i}|g_i|\), and let \(M\) contain the coordinatewise maximal pairs of fair and biased input counts in supported Fourier masks. For output type \(o\in\{0,1\}\), put \(v_0=1\), \(v_1=3/4\). The bound established computationally through arity eight is
\[
 (As+Bt)^2\ \le\ v_o\max_{(a,b)\in M}\left(a s^2+\tfrac43 b t^2\right)
 \qquad(s,t\ge0). \tag{1}
\]

Here is why checking rows separately suffices. Suppose the gain rows are \((A,B),(C,D)\), with positive Perron root \(\rho\), and both rows satisfy (1). If \(t>0\) were a feasible cost ratio, every first-row mask would have \(a+bt<\rho^2\), and every second-row mask would have \(a+bt<\rho^2t\). Apply (1) in direction \((1,z)\), where \(z=\sqrt{3t/4}>0\). It gives
\[
 A+Bz<\rho,\qquad C+Dz<\rho z.
\]
Thus \(\rho-D>0\) and
\[
 BC\le B(\rho-D)z<(\rho-A)(\rho-D)=BC,
\]
a contradiction. The conclusion excludes the strict exponential gap; it does not assert that every other amplification mechanism fails.

**Exact computations.** Direct truth-table enumeration through arity four gave 193 distinct fair-output rows and 103 distinct biased-output rows. Of 9,213 irreducible row pairs, 4,619 had \(\rho>1\). Every one of those 4,619 failed the feasibility test by an exact quadratic-number comparison. The numerically closest pair had gain rows \((1/2,1),(1,0)\) and maximal masks \((1,1),(2,0)\); its exact squared-gain to degree-growth ratio is \((9+\sqrt{17})/16<1\).

For larger gates, the counts below are **typing, derivative-sign, output-type and support-ideal cases**, not truth-table counts. The last column was resolved using integer layer counts. At arity eight, all 54 outstanding cases had fair output; the final pass excluded all 1,938 candidate gain thresholds in 685 branch nodes.

| Arity | Excluded by first exact bounds | Remaining, then excluded |
|---:|---:|---:|
| 2 | 9 | 0 |
| 3 | 52 | 0 |
| 4 | 195 | 0 |
| 5 | 592 | 0 |
| 6 | 1,581 | 8 |
| 7 | 3,893 | 55 |
| 8 | 7,190 | 54 |

The reductions and certificate checks were as follows:

1. Under the product input distribution, \(\operatorname{Cov}(f,X_i)=\operatorname{Var}(X_i)g_i\). Projecting onto the orthogonal centered spins gives \(\sum_i\operatorname{Var}(X_i)g_i^2\le v_o\). With \(u\) fair and \(m\) biased inputs this implies \(A^2/u+3B^2/(4m)\le v_o\), omitting absent groups. If the full input mask is supported, Cauchy–Schwarz already gives (1). An entirely inactive input type can be dropped. These cases do not require enumeration.
2. Reflect fair gate coordinates to align their derivatives, and partition the biased coordinates by derivative sign into groups of sizes \(m-j,j\). Put \(n=(u,m-j,j)\), \(D_0=2^u4^m\). For each triple \(p=(a,b,c)\) of group Hamming weights, let \(H_p\) count the inputs in that layer with output \(-1\), and put \(w_p=3^{m-b-c}\). Then \(0\le H_p\le\prod_i\binom{n_i}{p_i}\), and stationarity is \(\sum_p w_pH_p=(2-o)D_0/4\). Conditional expectation on one bit gives
   \[
   D_0 A=\sum_p(4a-2u)w_pH_p,\qquad
   3D_0 B=\sum_p\bigl(16(b-c)-4(m-2j)\bigr)w_pH_p .
   \]
   In particular, with only biased inputs and \(m\ge1\), a fair output is impossible at **any** arity: modulo three the mass is the single all-minus truth-table entry, hence zero or one, whereas \(4^m/2\equiv2\pmod3\).
3. For each count pair \((a,b+c)\) outside the downward closure of \(M\), the sum of raw-bit multilinear coefficients with group counts \(p\) vanishes. By finite differences this gives the layer equation
   \[
   \sum_{q\le p}(-1)^{|p|-|q|}
      \prod_i\binom{n_i-q_i}{p_i-q_i}H_q=0.
   \]
   The raw-bit coefficients of the negative-output indicator are integers. Differentiating a monomial of type \((a,b)\) leaves denominator dividing \(2^{a+2b-1}\) for a fair derivative and \(2^{a+2b-2}\) for a biased derivative. Taking the largest applicable denominator over the ideal therefore gives exact gain lattices.
4. Floating LP solutions only suggested cuts. For layer equalities \(EH=e\), caps \(k_i\), and objective \(c^TH\), each rounded rational multiplier \(y\) was checked using the exact upper bound \(y^Te+\sum_i k_i\max(0,c_i-(E^Ty)_i)\). Directional bounds could then be rounded down to the gain lattice. To test (1) exactly, set \(x=s^2,\ y=4t^2/3\), and normalize by \(ax+by\le1\) for all masks. The objective is \((\sqrt{Ux}+\sqrt{Vy})^2\), with \(U=A^2,\ V=3B^2/4\). It suffices to check polygon vertices and, on each edge with \(ab>0\), its feasible stationary point \((U/(a^2R),V/(b^2R))\), \(R=U/a+V/b\). Vertex comparisons use rational arithmetic by testing the sign before squaring.
5. The remaining cases used integer splits on layer counts. The eight-input check also split on integer carries: the mass contributed by layers with \(m-b-c<d\) equals the prescribed total mass modulo \(3^d\), since every omitted weight is divisible by \(3^d\). Branch rejection used integer multiplier inequalities, not a solver’s infeasibility status.

**Lean status.** The following two arithmetic lemmas elaborated without errors in Turn 7. The submission as a whole did **not** compile: the separate `perron` definition required `noncomputable`, and the modular-mass theorem lacked a `Fintype (Cube ι)` instance at statement elaboration. The Python row certificates were not formalized.

```lean
namespace MixedStationary

abbrev Counts := ℕ × ℕ

def Fits (M N : Finset Counts) (L t : ℝ) : Prop :=
  (∀ p ∈ M, (p.1 : ℝ) + (p.2 : ℝ) * t < L) ∧
  (∀ q ∈ N, (q.1 : ℝ) + (q.2 : ℝ) * t < L * t)

def Local (M : Finset Counts) (v A B : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∃ p ∈ M,
    (A*s + B*t)^2 ≤ v * ((p.1 : ℝ)*s^2 + (4/3 : ℝ)*(p.2 : ℝ)*t^2)

theorem feasible_iff (M N : Finset Counts) (hM : M.Nonempty) (hN : N.Nonempty)
    (L : ℝ) :
    (∃ t : ℝ, 0 < t ∧ Fits M N L t) ↔
      (∀ p ∈ M, (p.1 : ℝ) < L) ∧
      (∀ q ∈ N, (q.2 : ℝ) < L) ∧
      ∀ p ∈ M, ∀ q ∈ N,
        (p.2 : ℝ)*(q.1 : ℝ) < (L-(p.1 : ℝ))*(L-(q.2 : ℝ)) := by
  constructor
  · rintro ⟨t, ht, h₀, h₁⟩
    have hd (q : Counts) (hq : q ∈ N) : 0 < L - (q.2 : ℝ) := by
      by_contra! hn
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hn ht.le,
        h₁ q hq, (show 0 ≤ (q.1 : ℝ) by positivity)]
    refine ⟨?_, fun q hq => sub_pos.mp (hd q hq), ?_⟩
    · intro p hp
      linarith only [h₀ p hp, mul_nonneg (show 0 ≤ (p.2 : ℝ) by positivity) ht.le]
    · intro p hp q hq
      have ha : (p.2 : ℝ)*t < L-(p.1 : ℝ) := by linarith only [h₀ p hp]
      have hc : (q.1 : ℝ) ≤ (L-(q.2 : ℝ))*t := by nlinarith only [h₁ q hq]
      calc
        (p.2 : ℝ)*(q.1 : ℝ) ≤ (p.2 : ℝ)*((L-(q.2 : ℝ))*t) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = ((p.2 : ℝ)*t)*(L-(q.2 : ℝ)) := by ring
        _ < _ := mul_lt_mul_of_pos_right ha (hd q hq)
  · rintro ⟨_, hd, hpair⟩
    let l (q : Counts) : ℝ := (q.1 : ℝ)/(L-(q.2 : ℝ))
    obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image N l hN
    have hz : 0 ≤ l q := div_nonneg (by positivity) (sub_pos.mpr (hd q hq)).le
    have hi (p : Counts) (hp : p ∈ M) : (p.2 : ℝ)*l q < L-(p.1 : ℝ) := by
      dsimp only [l]
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (sub_pos.mpr (hd q hq))).mpr (hpair p hp q hq)
    let e (p : Counts) : ℝ := (L-(p.1 : ℝ)-(p.2 : ℝ)*l q)/((p.2 : ℝ)+1)
    have he (p : Counts) (hp : p ∈ M) : 0 < e p :=
      div_pos (sub_pos.mpr (hi p hp)) (by positivity)
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image M e hM
    refine ⟨l q + e p, add_pos_of_nonneg_of_pos hz (he p hp), ?_, ?_⟩
    · intro s hs
      have bound : e p ≤ (L-(s.1 : ℝ)-(s.2 : ℝ)*l q)/((s.2 : ℝ)+1) := hmin s hs
      have margin := (le_div_iff₀ (show 0 < (s.2 : ℝ)+1 by positivity)).mp bound
      nlinarith only [margin, he p hp]
    · intro s hs
      have lo : (s.1 : ℝ)/(L-(s.2 : ℝ)) < l q + e p :=
        lt_of_le_of_lt (hmax s hs) (lt_add_of_pos_right _ (he p hp))
      have bound := (div_lt_iff₀ (sub_pos.mpr (hd s hs))).mp lo
      nlinarith only [bound]

theorem no_gap_of_local {M N : Finset Counts} {A B C D ρ : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (eig : (ρ-A)*(ρ-D) = B*C)
    (row₀ : Local M 1 A B) (row₁ : Local N (3/4) C D) :
    ¬ ∃ t : ℝ, 0 < t ∧ Fits M N (ρ^2) t := by
  rintro ⟨t, ht, h₀, h₁⟩
  let z : ℝ := Real.sqrt (3*t/4)
  have hz : 0 < z := by dsimp [z]; positivity
  have hz2 : z^2 = 3*t/4 := Real.sq_sqrt (by positivity)
  obtain ⟨p, hp, e₀⟩ := row₀ 1 z (by norm_num) hz.le
  obtain ⟨q, hq, e₁⟩ := row₁ 1 z (by norm_num) hz.le
  rw [hz2] at e₀ e₁
  have b₀ : (A + B*z)^2 < ρ^2 := by nlinarith only [e₀, h₀ p hp]
  have b₁ : (C + D*z)^2 < (ρ*z)^2 := by
    rw [mul_pow, hz2]
    nlinarith only [e₁, h₁ q hq]
  have unsq {x y : ℝ} (hy : 0 < y) (hxy : x^2 < y^2) : x < y := by
    by_contra! hn
    nlinarith only [hxy, mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ x+y by linarith only [hn, hy])]
  have ha : B*z < ρ-A := by linarith only [unsq hρ b₀]
  have hc : C < (ρ-D)*z := by nlinarith only [unsq (mul_pos hρ hz) b₁]
  have hd : 0 < ρ-D := by
    by_contra! hn
    linarith only [hc, hC, mul_nonpos_of_nonpos_of_nonneg hn hz.le]
  exact (lt_irrefl (B*C)) (calc
    B*C ≤ B*((ρ-D)*z) := mul_le_mul_of_nonneg_left hc.le hB
    _ = (B*z)*(ρ-D) := by ring
    _ < (ρ-A)*(ρ-D) := mul_lt_mul_of_pos_right ha hd
    _ = B*C := eig)

end MixedStationary
```

For this line of attack, a strict-gap witness now requires at least one gate of arity nine or greater that **violates (1)**. Finding such a row is necessary, not sufficient: it would still need a stationary partner passing the pairwise feasibility test.
