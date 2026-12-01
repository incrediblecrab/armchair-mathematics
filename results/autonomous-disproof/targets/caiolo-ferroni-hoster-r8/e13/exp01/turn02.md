REPORT:

**No counterexample in ranks 6–14.** The exact computation tested 36 matroids: mask 5, A only, B only, and A+B at each rank. In every case \(H^*(0)>0\), and the direct Sturm certificate was
\[
(\deg H^*,\ \deg\operatorname{sqf}(H^*),\ V(-\infty),\ V(0))
=(r-1,r-1,r-1,0).
\]
Thus every polynomial had \(r-1\) distinct, strictly negative roots: **root-count deficit zero**.

**The predicted span interaction occurred.** At rank 14, exactly \(476{,}837{,}158{,}203{,}125\) two-dimensional subspaces were spanned under each single deletion but not under A+B. Such losses occurred in every dimension from 2 through 7 and in no others. The computation tested span at every dimension by comparing the retained-point count with that of every ambient hyperplane of the subspace. It then used only spanned endpoints, with exact upper-flat multiplicities, in \(BH^*=R\).

Let \(\rho\) be the third-smallest root magnitude divided by the second-smallest. Rational root isolation gave these rank-14 enclosures:

| Restriction | Retained points | Exact enclosure for \(10^{12}\rho\) |
|---|---:|---:|
| Mask 5 | 427,253,906 | [1214023634413, 1214023634414] |
| A only | 329,597,656 | [1211664712051, 1211664712052] |
| B only | 415,046,875 | [1214364983247, 1214364983248] |
| A+B | 317,390,625 | [1211979492016, 1211979492017] |

A+B widened the targeted gap relative to mask 5 at ranks 6–11 and narrowed it at ranks 12–14. At rank 14, **A alone came closer to collision than A+B**: the interaction destroyed flat spans but did not reinforce the narrowing. This rules out the specified cases as counterexamples, not the family at higher ranks or the conjecture in general.
