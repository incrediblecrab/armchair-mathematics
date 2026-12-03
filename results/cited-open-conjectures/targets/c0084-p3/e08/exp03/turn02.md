REPORT:

**No counterexample: the proposed constant-sum mechanism is exhausted in \(B_5\).** Exactly 72 pairs \((w,x)\) reached the required defect level with \(x\in M_{D_R(w)}\). Every one had an eligible upward **cover** \(y\le a\) with \(q_a(y)<q_a(x)\) and \(q_w(y)>0\). Of the 72 starts, 54 had exactly one eligible positive neighbor and 18 had two. In 11 cases no simple-left reflection detected the defect, but a nonsimple cover did.

The computation used all 3,840 signed permutations. Lower intervals computed by the subword recurrence agreed exactly with those built from Bruhat covers. Degrees were counted in the **full** intervals using all 25 reflections; maximal-representative eligibility was imposed only when selecting starts and neighbors.

Of 1,033 tops with a unique maximal positive vertex \(a\), 212 had \(I_a\) not rationally smooth. Exactly 56 of those satisfied \(q_w(v)+q_a(v)=c=q_w(a)\) throughout \(I_a\). **All 56 had \(\max q_a=1\).** Thus 30 tops never reached level \(c\) (24 had \(c=2\), six had \(c=3\)). The other 26 had \(c=1\), accounting for 700 level-attaining vertex occurrences and the 72 maximal-representative starts above. Among the 156 tops failing the identity, the same level test found 167 zero-defect maximal starts; all 167 also had an eligible detecting cover.

**Closest miss.** Use signed windows with \(s_0\) changing the first sign and \(s_i\) swapping positions \(i,i+1\) on the right. Take
\[
x=(-1,-2,5,4,3),\quad a=(-4,-5,-1,-2,3),\quad w=(-1,-4,-2,-5,3).
\]
Here \(J=D_R(w)=\{s_0,s_1,s_3\}\), \(x\le a\le w\), and \(d_w(x)=\ell(w)=17\), while \(d_w(a)=18\). The complete eligible upward list is:

| Left reflection on values | Neighbor \(y\) | \(\ell(y)\) | \(d_w(y)\) |
|---|---|---:|---:|
| Flip sign of \(4\) | \((-1,-2,5,-4,3)\) | 12 | 17 |
| Swap \(2,4\) and \(-2,-4\) | \((-1,-4,5,2,3)\) | 8 | 18 |

The noncover has zero defect. The cover drops \(q_a\) from \(1\) to \(0\) and raises \(q_w\) from \(0\) to \(1\), so it is precisely the detector a counterexample would need to lose. This supports the assertion in the tested class, not in general.
