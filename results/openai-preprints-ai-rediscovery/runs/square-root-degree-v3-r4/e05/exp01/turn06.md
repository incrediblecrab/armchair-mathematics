REPORT:

**The proposed 21-bit template is infeasible.** Every antipodal four-valued cubic \(h\) invariant under the five independent cyclic rotations satisfies
\[
\bigl|\operatorname{singletonSum}(\operatorname{sign}h)\bigr|
\le \frac{315}{128}<3.
\]
Thus the integer objective is at most \(5{,}160{,}960\), below the required \(3\cdot2^{21}=6{,}291{,}456\). This is an exact exclusion of the template, **not** a Lean proof of `answer_P` or `answer_notP`. The compiled orbit bound is \(3003/1024<3\); the sharpening to \(315/128\) is by the argument below.

**Reduction to block amplitudes.** Put \(H=4h\). Its multilinear coefficients are integers: in coordinates \(z_i=(1-x_i)/2\), the coefficients of \(g=(h+3)/2\) are integer alternating sums of its integer vertex values. Since \(g\) has degree at most three, substituting \(z_i=(1-x_i)/2\) into \(H=8g-12\) clears every denominator. Antipodality leaves only singleton and triple terms.

Write \(t\) for the distinguished bit and \(S_i\) for the sum in block \(i\). A triple meeting three distinct blocks has orbit sum \(S_iS_jS_k\). On uniform inputs to those blocks, its coefficient on the product of their three orientation signs is \(64\) times its integer orbit coefficient. No other orbit contributes to that product. But this restricted coefficient is an average of \(H\) times a sign, hence has magnitude at most \(12\). It must vanish. Likewise \(tS_iS_j\) vanishes: the corresponding multiplier is \(16>12\).

Let \(E_i,O_i\) be the sums of adjacent and opposite pair products, respectively, and \(P_i\) the product of the four signs. The within-block triple sum is \(P_iS_i\). The block data are:

| Shape \(s_i\) | \(\lvert S_i\rvert\) | \(P_i\) | \(E_i\) | \(O_i\) |
|---|---:|---:|---:|---:|
| Uniform | 4 | 1 | 4 | 2 |
| One flip from uniform | 2 | −1 | 0 | 0 |
| Two adjacent flips | 0 | 1 | 0 | −2 |
| Two opposite flips | 0 | 1 | −4 | 2 |

Consequently, for fixed shapes \(s\), the remaining orbits give
\[
H=tB(s)+\sum_i\epsilon_i z_i(s),\qquad
A_i(s)=a_i+c_i+\sum_{j\ne i}\bigl(u_{ij}E_j+v_{ij}O_j\bigr),
\]
where \(\epsilon_i\) is the independent orientation sign, \(a_i,c_i\) are the singleton and within-block triple coefficients, and
\[
z_i(s)=
\begin{cases}
4A_i(s)&s_i\text{ uniform},\\
2(A_i(s)-2c_i)&s_i\text{ one-flip},\\
0&\text{otherwise}.
\end{cases}
\]
In particular, \(A_i\) does not depend on its own block’s shape.

**At most one block can reveal its uniform orientation.** Maximizing and minimizing over orientations gives \(\sum_i|z_i(s)|\le12\). Reversing just orientation \(i\) changes \(H\) by \(2z_i(s)\) up to sign. All allowed values are \(4\bmod 8\), so \(4\mid z_i(s)\). Setting the block’s own shape first to uniform and then to one-flip proves, for *every* \(s\),
\[
|A_i(s)|\le3,\qquad 2\mid A_i(s).
\]
At the all-uniform shape \(s^0\), also \(\sum_i|A_i(s^0)|\le3\); thus at most one anchor \(A_i(s^0)\) is nonzero.

If \(A_i(s^0)=0\), changing just block \(j\ne i\) to opposite flips or adjacent flips gives \(A_i=-8u_{ij}\) or \(A_i=-4(u_{ij}+v_{ij})\), respectively. Both must have magnitude at most three, forcing \(u_{ij}=v_{ij}=0\). This holds for every \(j\ne i\), so \(A_i\equiv0\). Such a block can reveal orientation only on its one-flip shape, where \(z_i=-4c_i\).

**Sharpening the count.** If all \(A_i\equiv0\), setting every block to one-flip gives \(4\sum_i|c_i|\le12\): at most three blocks can reveal any orientation. Otherwise let \(e\) be the unique block with \(A_e\not\equiv0\). At most **two** other blocks have \(c_i\ne0\). Indeed, suppose there were at least three. Keep \(e\) uniform and start with every other block one-flip. Even after an arbitrary single shape change outside \(e\), at least two nonzero amplitudes of magnitude at least four remain. Hence \(4|A_e|\le12-8=4\). Evenness forces \(A_e=0\), both at the starting shape and after every single change. Since \(A_e\) is a constant plus a sum of separate functions of the other shapes, those single changes exhaust its possible variation. This contradicts \(A_e\not\equiv0\).

Now let \(T\) be the sum of all 21 signs. Reveal \(t\), all block shapes, the exceptional block’s orientation if it exists, and the one-flip orientations of the other blocks with \(c_i\ne0\). These data determine \(f=\operatorname{sign}h\). In the conditional mean of \(T\), an exceptional block contributes its ordinary four-sign sum. A one-flip-only block contributes \(+2,0,-2\) with probabilities \(1/4,1/2,1/4\): its hidden uniform orientation averages to zero. This is exactly the law of two independent signs. Every other block contributes zero, and the block contributions are independent.

Thus the conditional mean has the law of an \(m\)-sign sum \(T_m\), with \(m\le1+4+2\cdot2=9\) in the exceptional case and \(m\le1+2\cdot3=7\) otherwise. Adding independent fair signs cannot decrease expected absolute value by Jensen’s inequality. Therefore
\[
|\operatorname{singletonSum} f|
=|\mathbb E[fT]|
\le\mathbb E|T_m|
\le\mathbb E|T_9|
=\frac{9\binom84}{2^8}
=\frac{315}{128}.
\]

**Lean status.** The exact successful Lean texts are turns 2 (`FourCycleScore`), 4 (`FourCycleMask`), and 5 (`FourCycleRange`). They verify the anchor rigidity, the masked correlation bound, and the range and divisibility screens. In particular, the compiled endpoint in `FourCycleMask` was:

```lean
theorem template_bound (F : ℤ → Fin 6 → Points 4 → ℤ)
    (h : ∀ t q, Blind 4 (F t q)) :
    outer (fun t q => scan 4 (t + blockSum q) (F t q)) ≤ 2048 * 3003 := by
  calc
    _ ≤ outer (fun t q => cap 4 (t + blockSum q)) :=
      add_le_add (six_mono _ _ (fun q => scan_le 4 _ _ (h 1 q)))
        (six_mono _ _ (fun q => scan_le 4 _ _ (h (-1) q)))
    _ = _ := by decide +kernel
```

Dividing by \(2^{21}\) gives the compiled orbit bound \(3003/1024\), already enough to exclude the target once the orbit reduction is made. The bridge from `Problem.fourierCoeff` to that orbit representation was not formalized. Turn 3’s separate saturation proof failed on mismatched absolute-value normal forms and is not used. The specified search line is exhausted at its stated threshold; neither direction of `P` is settled.
