REPORT:

**No counterexample.** The seed `UUVV` versus `UVUV` is the only pair of inequivalent 8:8 arrangements with matching typed-slot counts through three marks. For all 43 pairs of distinct equal-order rooted gadgets of orders 3–5, the seed agrees on colorings with at most three sources, differs on colorings with exactly four sources, and has unequal full stable specializations.

| Gadget order | Tree order | Gadget pairs | Trees tested | Distinct full \(F\) residues | Least weight cutoff separating all tested trees |
|---:|---:|---:|---:|---:|---:|
| 3 | 63 | 1 | 35 | 35 | 31 |
| 4 | 79 | 6 | 210 | 210 | 47 |
| 5 | 95 | 36 | 1,260 | 1,260 | 53 |

The residues were computed at \(q=2\bmod (2^{127}-1)\), where every required \(1-q^j\) is invertible. The cutoff column is an independent integer computation: it uses the coefficients of \(F=\operatorname{ps}(X_T)\) directly, conditioning on the root color and excluding that color at each child.

**Explicit near-match.** Take \(A=P_5\) rooted at its middle and \(B=P_5\) rooted at an endpoint. Identify the 16 skeleton leaves with gadget roots, using \(U=\texttt{AABB}\) and \(V=\texttt{ABAB}\). The two 95-vertex seed trees agree through weight 52, but
\[
[q^{53}]F_{UUVV}=2{,}090{,}651{,}481{,}795,\qquad
[q^{53}]F_{UVUV}=2{,}090{,}651{,}481{,}787.
\]
Their unrooted codes differ: the skeleton root is the unique centroid, and its two child subtrees are identical in `UVUV` but not in `UUVV`.

**Why the three-source tie is genuine.** The 35 arrangement orbits split into 33 singleton profiles and one doubleton. The seed profiles agree in all 2, 12, and 34 occupied typed-orbit bins for one, two, and three marks. A module without a source contributes \(q^{mc}C_R(q)\) for parent color \(c\), where \(m\) is the common gadget order. Thus only the typed positions of source-containing modules matter once total multiplicities are fixed. Four marks can detect what three miss: an `AA` sibling pair in each opposite half occurs **zero** times in `UUVV` and **once** in `UVUV`. A source-counting recurrence independently gave unequal exactly-four-source residues for every gadget pair.

**Larger gadgets cannot rescue this seed.** In fact, the possible exception in the proposed Gram-determinant obstruction—distinct rooted gadgets with identical messages—can be excluded. Write
\[
P_R(z)=z\prod_{B}H_B(z),\qquad H_R(z)=L(P_R)-P_R(z),\qquad L(z^k)=(1-q^k)^{-1}.
\]
For \(n=|R|\), the nonconstant coefficients of \(H_R\) are regular at the cyclotomic factor \(\Phi_n(q)\): child denominators involve only \(1-q^j\) with \(j<n\). Its leading coefficient is \((-1)^n\), and its constant coefficient has a simple pole there, solely from \(L(z^n)\). Consequently \(\Phi_n(q)z^nH_R(1/z)\) is Eisenstein at \(\Phi_n(q)\) in the local ring: its leading coefficient is a unit, all others are divisible by \(\Phi_n\), and its constant is exactly \(\pm\Phi_n\). Hence \(H_R\) is irreducible over \(\mathbb Q(q)\). Factoring \((H_R(0)-H_R(z))/z\) recovers the child messages up to units; their degree-determined leading signs fix those units. Induction therefore recovers the rooted tree.

Now fix a transcendental \(0<q<1\). Distinct equal-order messages are not proportional, even when evaluated only at \(q^i\) for \(i\ne c\): they have the same leading coefficient, and a polynomial identity on those infinitely many points is an identity everywhere. The weighted Gram determinant is therefore **strictly** positive for each parent-color exclusion. Applied first to \(A,B\), this makes the `AABB` and `ABAB` quartet messages different; applied to those quartet messages at the top, it gives \(F_{UUVV}(q)>F_{UVUV}(q)\). This rules out the unique three-slot-profile match for **every** equal gadget order. It does not settle Conjecture 2.11 outside this construction.
