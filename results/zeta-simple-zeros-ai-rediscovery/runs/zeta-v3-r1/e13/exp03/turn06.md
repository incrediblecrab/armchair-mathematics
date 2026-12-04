REPORT:

**The largest unconditional constant I established is \(\kappa=0\).** With the definitions unchanged and the supplied verified library, the Lean proof is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

The axiom audit for `Problem.answer` lists only `propext`, `Classical.choice`, and `Quot.sound`.

**The third-order finite-block inequality compiled.** Its complete Lean text is the Turn 4 `ThirdOrderCells` block, which exited successfully without `sorry`. The key result, `simple_or_cost`, does not require analyticity: three successive derivatives on \([0,1]\), with \(|f'''|\le6\), suffice. Here is why.

1. If \(f(r)=f'(r)=f''(r)=0\), fix \(x\ne r\) and set \(k=f(x)/(x-r)^3\). Then \(F(t)=f(t)-k(t-r)^3\) vanishes at \(r,x\), and \(F'(r)=F''(r)=0\). Applying Rolle’s theorem three times, each time between \(r\) and the preceding interior witness, gives \(f'''(w)=6k\). Hence \(|k|\le1\), so \(|f(x)|\le|x-r|^3\); this also holds at \(x=r\). If \(r\le3/4\), the sublevel set \(E=\{x\in[0,1]:|f(x)|\le1/64\}\) contains \([r,r+1/4]\); otherwise it contains \([r-1/4,r]\).
2. Suppose the endpoints have opposite signs, there is no simple root, and \(|E|<1/4\). Every root \(r\) is interior, has \(f'(r)=0\), and by step 1 has \(f''(r)\ne0\). Applying the same Taylor bound after subtracting \(f''(r)(x-r)^2/2\) bounds the remainder by \(|x-r|^3\). Thus for \(0<|x-r|<|f''(r)|/2\), the sign of \(f(x)\) is the sign of \(f''(r)\). Assigning that sign at each root extends the sign of \(f\) to a locally constant function on \([0,1]\). Its opposite endpoint values contradict the intermediate value theorem. Therefore a sign-changing cell has a simple interior root or costs at least \(1/4\) in sublevel length.
3. In `sign_block_bound`, assume that simple interior roots lift to simple critical zeros in pairwise disjoint cell regions. Choosing one zero per successful cell gives distinct zeros. When `zeroCount T > 0`, the denominator’s `finsum` has finite support, and that support contains the simple-zero set, so its `ncard` bounds the number chosen. Charging every remaining sign-changing cell by step 2 gives
   \[
   J\le N_0^*(T)+4\sum_j |E_j|.
   \]
   The loss factor \(4\) cannot be reduced uniformly by this local argument: for \(f(x)=(x-r)^3\), \(0<r<1/4\), the endpoints have opposite signs, there is no simple root, and \(|E|=1/4+r\).

**Finite-block evidence favors the narrower mesh.** For 64 Hardy-function cells of width \(k\pi/\log(H/(2\pi))\), the observed score was \(J/64-4\,\mathrm{mean}_j|E_j|\). Each cell used the same amplitude for its third-derivative normalization and sublevel threshold.

| Starting height \(H\) | \(J\), \(k=1\) | Score, \(k=1\) | Score, \(k=1\), doubled amplitude | Score, \(k=2\) | Score, \(k=3\) |
|---:|---:|---:|---:|---:|---:|
| 128 | 32 | 0.451925 | 0.403719 | −0.013497 | −2.008695 |
| 1024 | 30 | 0.421079 | 0.372904 | 0.336725 | −1.185274 |
| 4096 | 30 | 0.429160 | 0.388168 | 0.243892 | −1.054539 |

These are numerical observations, not certified bounds: the derivative estimate bounded the interpolating polynomial, with an empirical cushion for interpolation error. `density_of_block_scores` proves that eventual bounds \(J-4\sum_j|E_j|\ge qM\) and \(M\ge dN(T)\) would give \(\kappa=dq\) for \(q\ge0\). I did not establish these bounds with \(d,q>0\) for the actual Hardy function. The narrow mesh is promising for this statistic, but neither a certified finite block nor the observed positive scores would by themselves prove positive lower density.
