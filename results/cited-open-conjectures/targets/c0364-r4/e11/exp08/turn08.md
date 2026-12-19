REPORT:

**No counterexample exists in the proposed family with fat-hook heights 3–5, even with no width cutoff.** At widths at most 8, there were 341,218 size-compatible parameter pairs up to channel exchange. Exactly 16,738 had three base labels: all 5,157 collinear cases gave \(H(0),\ldots,H(4)=(1,3,5,7,9)\), and all 11,581 noncollinear cases gave \((1,3,6,10,15)\). This rules out the proposed counterexample route, not a counterexample to KTT elsewhere.

**Exact label test.** For a fat hook \(F\), rectangle \((a,a)\), and six-part label \(\eta\) of size \(|F|+2a\), set
\[
d_i=\min(\eta_i,F_{i-1})-\max(F_i,\eta_{i+1}),\qquad F_0=+\infty,\quad \eta_7=0.
\]
By two applications of Pieri and \(s_{(a,a)}=h_a^2-h_{a-1}h_{a+1}\), these are the intermediate-row interval lengths. At most three are positive. The coefficient is one exactly when all \(d_i\ge0\) and \(2\max_i d_i\le\sum_i d_i\); otherwise it is zero. Applying the same test to \(\eta^*_i=L-\eta_{7-i}\) in the second channel therefore counts the packed LR coefficient without weights.

**Why the cutoff can be removed.** For the 45 unordered pairs of height patterns, the Horn cones in width coordinates \((a,u-v,v,b,w-z,z,L)\) triangulated into 276 simplicial cones, each verified unimodular in its saturated span. All 375 type-specific primitive rays had an integral label. Thus every admissible integral parameter is \(y=\sum_i n_i r_i\) on its ray support, with \(n_i\ge1\). Its seed is \(y_0=\sum_i r_i\). Adding ray labels embeds a translate of the seed fiber in the fiber at \(y\), and a translate of the latter in the fiber at \((\max_i n_i)y_0\). Consequently the base count cannot decrease, and the two fibers have the same direction space.

| Integral labels at the seed | Distinct positive-width seeds | Certified fiber dimension |
|---|---:|---:|
| 1 | 1,152 | 0 |
| 2 | 983 | 1 |
| 3 | 517 | 2 |
| At least 4 | 1,306 | Not needed |

For every two-dimensional seed, the computation found at least three distinct moves \(e_i-e_j\) in its plane that decrease each integral defining slack by at most one. At a relative-interior integral label, every nonconstant slack is at least one, so all three moves give further labels. **A base-three extension therefore has no interior integral label.** Ehrhart reciprocity gives \(H(-1)=0\); together with \(H(0)=1\), \(H(1)=3\), and LR stretching polynomiality, this forces \(H(M)=\binom{M+2}{2}\) in dimension two. Dimension one forces \(H(M)=2M+1\).

For a reproducible example, take \(D_1=D_3=(1,1)\), \(D_2=D_4=(2,1,1)\), and \(L=2\). At scale \(M\) the complete label list is
\[
(2M,\,2M-j,\,2M-i,\,i,\,j,\,0),\qquad 0\le j\le i\le M.
\]
It has exactly three labels at \(M=1\) and \(\binom{M+2}{2}\) at every scale.
