REPORT:

**Neither eleven-type lift can be a counterexample for any dyadic \(q\ge8\).** At the proposed length \(10q-5\), every admissible sequence in the pairs family has \(N_{5q}\ge738\); every one in the directed-edge family has \(N_{5q}\ge348\). These bounds hold even without the odd-height restriction.

The exact computation used modulus \(4\). I enumerated all \(x\in\{0,1,2,3\}^{11}\) with \(\sum x_i=20\) and \(\sum x_iv_i=0\bmod4\), where \(v_i\) are the projected points. For each of the 286 capacity vectors \(b\) obtained by removing three copies from \((3,\ldots,3)\), I tested all \(4^6\) normalized height assignments. For each assignment \(h\), the indexed count was
\[
N_{20}=\sum_{\substack{x\le b\\\sum x_i h_i=0\bmod4}}\prod_i\binom{b_i}{x_i},
\]
with the sum over the enumerated profiles. Normalizing the five forced-column heights to zero loses no assignments: their augmented determinant is a unit modulo \(4\), and subtracting an affine function does not change the height sum of a projected zero-sum profile of length \(20\).

| Family | Projected profiles before capacity filtering | Minimum \(N_{20}\), odd height total | Minimum \(N_{20}\), even height total |
|---|---:|---:|---:|
| Units, pairs, all-ones | 1,128 | 738 | 2,025 |
| Zero and directed edges | 1,130 | 348 | 729 |

**Why this covers every exponent:** Write \(q=4t\) and the actual capacities as \(c_i=q-1-d_i\). Their total deficit is \(\sum d_i=q-6=4t-6\). Type \(i\) therefore supplies \(\lfloor c_i/t\rfloor=3-\lfloor d_i/t\rfloor\) disjoint blocks of \(t\) copies. Since \(\sum_i\lfloor d_i/t\rfloor\le3\), the available block counts dominate one of the tested capacity vectors. Each indexed 20-block zero sum modulo \(4\) gives a distinct \(20t=5q\)-term zero sum modulo \(q\): taking whole blocks multiplies every coordinate sum by \(t\).

The proposed obstruction is therefore ruled out across the entire parameter range, not just at \(q=8\). This is consistent with Conjecture 1.1 but does not settle it outside these two families.
