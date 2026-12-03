REPORT:

No Boolean seed was found, and neither `answer_P` nor `answer_notP` was proved in Lean. The strongest exclusion does not require orbit invariance or Booleanity: **every \([-1,1]\)-valued function on 15 bits of degree at most seven has singleton sum at most \(1857/704<\sqrt7\)**. This excludes the degree-seven cutoff, not a lower-degree function beating its own smaller cutoff.

Here are rational certificates. Write \(\sigma(f)\) for the singleton sum. Average \(f\) over coordinate permutations, then take its odd part. Both operations preserve \(\sigma(f)\), the degree bound, and the range bound. For odd \(n\), let \(g_j\) be the resulting value on layer \(j<n/2\), counting negative coordinates. Put
\[
w_j=2\binom nj(n-2j),\qquad
A_{rj}=\sum_i(-1)^i\binom ri\binom{n-r}{j-i},
\]
where the rows are the odd \(r>d\) in increasing order. Pairing complementary layers gives \(2^n\sigma(f)=w\cdot g\). For a fixed subset of size \(r\), its unnormalized Walsh coefficient is \(2\sum_j A_{rj}g_j\), so \(Ag=0\). Thus any rational \(y\) certifies \(\sigma(f)\le 2^{-n}\lVert w+yA\rVert_1\). The exact evaluations are:

| \(n,d\) | \(y\), in row order | Certified upper bound |
|---|---|---:|
| 13, 5 | \((10296,-858,312,92)/35\) | \(327/140\) |
| 15, 7 | \((-390,2340/11,120/11,-36/11)\) | \(1857/704\) |
| 17, 5 | \((11152/7,3740/7,46240/77,20400/77,-3536/77,-158/77)\) | \(403/154\) |
| 19, 9 | \((1292,-2584/3,2584/13,570/13,-92/39)\) | \(783/256\) |

**Integrality further excludes every coordinate-transitive balanced Boolean seed at these four cutoffs.** Let \(B=2^{d-1}\), \(q_S=B\widehat f(S)\), and \(Q_r=\sum_{|S|=r}q_S\). In \(0/1\) indicators, \((1-f)/2\) has integer multilinear coefficients by Möbius inversion. Substituting \((1-x_i)/2\) for the indicators shows \(q_S\in\mathbb Z\). In fact every \(Q_r\) is even for balanced \(f\) and \(d\ge2\): put \(G(t)=\sum_r Q_rt^r\). Then \(G(1-2z)\) is \(B\) times the diagonal restriction of \(f\) in indicator coordinates, so its constant is \(\pm B\) and its nonconstant coefficients are divisible by \(2B=2^d\). Consequently every coefficient below degree \(d\) of \(G(1+u)\) is even. Modulo two, \(G(t)=c(t-1)^d\); balance gives \(G(0)=0\), hence \(c=0\).

Combining evenness with the table, the only \(Q_1\) that could beat the respective cutoffs are \(\{36\}\), \(\varnothing\), \(\{36,38,40\}\), and \(\{770,772,\ldots,782\}\). Transitivity makes \(Q_1\) a multiple of \(n\), which eliminates every candidate.

**Orbit-table results.** The 13-bit quintic searches excluded both the 216-sign rotated-four-block family and the 256-sign symmetric-triple family, closing the integer-dual branch trees in 19 and 13 nodes respectively. Without orbit invariance, the antipodal layer-sum test left five possible 13-bit quintic profiles:
\[
(Q_1,Q_3,Q_5)=(36,-72,52),(36,-64,44),(36,-56,36),(36,-48,28),(36,-64,12).
\]
These are necessary profiles, not witnesses: the test requires each layer sum \(B^{-1}\sum_r A_{rj}Q_r\) to have magnitude at most \(\binom nj\) and parity \(\binom nj\bmod 2\). Adding cyclic orbit-size constraints eliminated all profiles for a cycle on all coordinates or on all but a fixed selector, at both 13 and 17 bits.

At 17 bits, the parity, integer-dual, enumeration, and SAT searches together excluded all 16 distinct symmetric-block families in Turn 3 and the six additional cyclic-block families in Turn 4. At 19 bits, the integer search excluded **30 of the 31** degree-nine families in Turn 5. The remaining family has three interchangeable, independently rotated six-blocks and one fixed selector: 560 antipodal signs. Its longer run timed out after 1,223 nodes and 1,018 LP solves. That family is unresolved, not excluded.

The completed families cannot supply a seed at their tested cutoffs. The remaining finite search is still viable, but none of the exclusions bounds the ratio uniformly in dimension, and none of the surviving real or integer profiles supplies a Boolean function.
