REPORT:

**No counterexample.** The cut \(-1/6\) fails for individual hyperplanes, but **\(-1/9\) is a strict separator for every nonzero hyperplane contribution** in the proposed two-line extensions. This holds for every simple rank-five seed on at most eight points, even with arbitrarily many new points on the two lines, provided the new points are ordered last. Thus H1 produces neither a negative full discriminant nor disjoint negative-sign regions.

The seed census contained 244 nonisomorphic matroids: \(1,4,22,217\) on \(5,6,7,8\) points, respectively. Of 26,630 seed–proper-flat pairs, 7,268 had \(S_N(-1/6)>0\) and 511 had equality. The largest normalized score was \(1/162\), attained by 237 seeds. I selected three nonisomorphic maximizers, each with a four-point Boolean coatom \(K\) and preserved contribution \(S_N=t+8t^2\).

For each seed I computed the full \(G=A+Bt+Ct^2\) for all 129 distinct labeled multiplicity assignments with zero to two new points per line. The minimum discriminant in each row occurred before adding any points.

| Rank-three dual \(N^*\) of the seed | Unextended \((A,B,C)\) | Distinct full \(G\) | Range of \(B^2-4AC\) |
|---|---:|---:|---:|
| Eight points; exceptional lines of sizes 5 and 4 meeting once | \((21,729,1459)\) | 25 | 408,885–17,082,685 |
| Fano plane with one parallel copy | \((20,638,1228)\) | 18 | 308,804–13,643,716 |
| \(U_{3,4}\) with every point doubled | \((15,491,983)\) | 9 | 182,101–7,654,917 |

**Certificate for arbitrary multiplicities.** A hyperplane missing \(p\) has at most eight points: each new point it contains excludes its anchor, and it contains at most one point of each extended line. Its restriction is therefore covered by the rank-five census. A hyperplane containing \(p\) starts from \(F\oplus p\), where \(F\) is a rank-four flat on at most seven points. Its contribution is multi-affine in the two multiplicities: along a flag, at most one individual new point per line can appear before the flag contains that entire line. The prefix used in the join test consists only of old points, so that filter preserves multi-affinity.

Across all 64 possible rank-four restrictions, I computed the constant, two first differences, and mixed difference by exact flag counts. Together with the rank-five census these gave 1,659 distinct nonzero coefficient triples \(Q\), with
\[
\max_Q 81Q(-1/9)=-1.
\]
Consequently \(G(-1/9)<0\). Since \(A,C>0\), \(G\) has two distinct negative roots, and \(H^*(x)=(1+x)^5G(x/(1+x)^2)\) has five distinct negative roots.

The choice of cut matters. For multiplicities at most two, the **sharp** common interval for \(q=-t\) was
\[
\frac{896-\sqrt{576376}}{1530}<q<\frac18,
\]
with endpoints forced by \(74+896t+765t^2\) and \(t+8t^2\), respectively. But even \(-1/10\) fails at larger multiplicity. Take \(N=U_{2,5}\oplus\{h,k,z\}\), with \(h,k,z\) coloops and \(U_{2,5}\) labeled \(0,\ldots,4\). Order the old points \(z,0,h,k,p,1,2,3,4\), then add \(m\) points on each of \(ph,pk\). For \(H=E\setminus\{z\}\), the exact evaluation is
\[
100S_H(-1/10)=25m^2-170m-291.
\]
At \(m=9\) this is \(204>0\), yet the full \(G=400+9766t+16069t^2\) has discriminant \(69{,}664{,}356>0\). The obstruction is local; the evidence from this family favors Conjecture 7.3.
