REPORT:

**The weight vector \((6,5,3,3,3,3,3,4,4,4)\) is excluded.** No ten-bit table with these weights has \(N>0\) and \(N^2>1024^2D\). The exclusion holds even for arbitrary \(f:\{-1,1\}^{10}\to[-1,1]\), without block symmetry, antipodal symmetry, or fixed tile counts. It is sharp: a dictator on coordinate \(i\) gives \(N=1024w_i\) at \(D=w_i^2\). This settles the proposed search, **not** `answer_P` or `answer_notP`.

**Formal status.** Turn 6 compiled the integer certificate checks `TenWeight.check` and `TenWeight.cover`, the following bound, and `TenWeight.cube_of_profiles` with the four finite profile identities as hypotheses. Their Lean definitions and proofs are in that turn. The checked layer bound has signature:

```lean
theorem layer (d : Fin 155) (g : Cell → ℝ)
    (hg : ∀ c, |g c| ≤ (mass c : ℝ))
    (hz : ∀ k, d.val < cost k → ∑ c, g c * (phi k c : ℝ) = 0) :
    (∑ c, g c * (lin c : ℝ)) ≤ 1024 * Real.sqrt (d.val : ℝ)
```

Turn 7 attempted to discharge the four identities by `decide` and conclude `TenWeight.noWin`. It returned **no output artifact**, so I cannot report that end-to-end Lean theorem as compiled. The identities and their use have the following direct argument.

1. Write \(x_i\) for the sign of coordinate \(i\). Group the 1024 inputs by \(c=(h,t,u)\), where \(h=\mathbf1_{x_1\ne x_0}\), and \(t,u\) count coordinates disagreeing with \(x_0\) among the five weight-3 and three weight-4 coordinates, respectively. There are 48 cells. Choosing \(x_0\) and the two disagreement subsets gives cell mass \(M_c=2\binom5t\binom3u\). Set \(g_c=\sum_{x\in c}f(x)x_0\); then \(|g_c|\le M_c\). Since \(\sum_i w_ix_i=x_0L_c\) with \(L_c=38-10h-6t-8u\), the numerator is exactly \(N=\sum_c g_cL_c\). Merging the two weight-3 blocks here imposes no symmetry on \(f\): \(g_c\) is a sum, not a common function value.
2. Index rows by \(k=(b,j,l)\in\{0,1\}\times\{0,\ldots,5\}\times\{0,\ldots,3\}\), and put \(a=(1+b+j+l)\bmod 2\). Sum the characters whose supports select coordinates 0 and 1 according to \(a,b\), and select \(j,l\) coordinates from the two peripheral groups. Each support has cost \(C_k=36a+25b+9j+16l\). Their character sum at \(x\in c\) is \(x_0\phi_{kc}\), where
   \[
   \phi_{kc}=(-1)^{bh}K_5(j,t)K_3(l,u),\qquad
   K_n(j,t)=\sum_i(-1)^i\binom ti\binom{n-t}{j-i}.
   \]
   Indeed, selecting \(i\) disagreements contributes sign \((-1)^i\) relative to \(x_0\), and the total support size is odd. Multiplying the character sum by \(f(x)\) and summing over \(x\) gives \(\sum_c g_c\phi_{kc}=1024\sum_S\widehat f(S)\) over the indicated supports. Thus this row vanishes whenever \(C_k>D\) under the Fourier cap hypothesis.
3. For each interval below, the packed integer multipliers \(y_k\) from turn 4 are supported on rows with \(C_k\) **above the interval's upper endpoint**. For the listed positive denominator \(q\), let \(U=\sum_c M_c|qL_c-\sum_k y_k\phi_{kc}|\). Subtracting the vanishing rows gives \(|qN|\le U\). The integer checks give \(U^2\le(1024q)^2D_{\min}\), so the certificate covers every cap in its interval, including equality cases.

| \(D\) | \(q\) | \(U\) |
|---:|---:|---:|
| 0–8 | 1 | 0 |
| 9–15 | 1 | 3072 |
| 16–24 | 1 | 4096 |
| 25–33 | 6 | 30720 |
| 34–35 | 1 | 5376 |
| 36–40 | 12 | 73728 |
| 41–49 | 10 | 65556 |
| 50–60 | 10 | 72144 |
| 61–69 | 8 | 63976 |
| 70–85 | 5 | 42728 |
| 86–112 | 4 | 37864 |
| 113–154 | 1 | 10232 |

The total squared weight is \(154\), so larger caps follow from the bound at \(154\). The LP was used only to *find* multipliers; the exclusion rests on integer inequalities. Freeing the tile counts therefore cannot produce a strict win in this direction.
