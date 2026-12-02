REPORT:

**The assertion is false in finite type \(F_4\).** Write \(s_v\) for reflection with normal \(v\). In the standard orthonormal basis, take the folded generators
\[
a=s_{(e_1-e_2-e_3-e_4)/2},\qquad b=s_{e_4},\qquad
c=s_{e_3-e_4},\qquad d=s_{e_2-e_3}.
\]
Let \(\Omega=-I\) be the longest element and set
\[
J=\{b,c\},\qquad w=\Omega ad,\qquad x=\texttt{abcdcbacbdcb}.
\]
Here \(W_J\) has order \(8\), \(D_R(x)=D_R(w)=J\), and \(\ell(x)=12\), \(\ell(w)=22\). The start is flat: \(d_w(x)=22\).

**Positive witness.** Put \(u=s_{e_2+e_4}x\) and \(z=ub\). Then \(x\lessdot u\lessdot z\le w\), with
\[
(\ell(u),D_R(u),d_w(u))=(13,\{c\},23),\qquad
(\ell(z),D_R(z),d_w(z))=(14,J,23).
\]
Thus the positive cover \(u\) is ineligible, while \(z\) belongs to \(M_J\) but is not a reflection neighbor of \(x\).

**Complete eligible endpoint list.** Testing all 24 left reflections gives exactly four \(y=s_vx\) with \(x<y\le w\) and \(J\subseteq D_R(y)\):

| Normal \(v\) | Reduced word for \(y\) | \(\ell(y)\) | \(d_w(y)\) |
|---|---|---:|---:|
| \(e_4\) | `abacdcbacbdcb` | 13 | 22 |
| \(e_3-e_4\) | `acbcdcbacbdcb` | 13 | 22 |
| \(e_3\) | `cbacbcdcbacbdcb` | 15 | 22 |
| \(e_3+e_4\) | `bacbacdcbacbdcb` | 15 | 22 |

The degrees admit a short exact check. Put \(P=e_1\), \(Q=e_1+e_2\). Since \(\Omega\) reverses Bruhat order and \(a,d\) commute, \(g\le w\) iff both \(a,d\) occur in the support of \(\Omega g\). Their omission is detected by fixing \(P,Q\), respectively. Hence
\[
g\le w\quad\Longleftrightarrow\quad gP\ne-P\ \text{and}\ gQ\ne-Q.
\]
At \(g\le w\), the only reflection normals that can leave the ideal are therefore the root lines parallel to \(P+gP\) or \(Q+gQ\). Now \(xP=e_3\) and \(xQ=e_3+e_4\). At \(x\) and each of the four table entries, the two sums give distinct root lines: one has two nonzero coordinates and the other has four. Thus exactly \(24-2=22\) reflections stay inside. At both \(u\) and \(z\), the two sums **coincide** at \(e_1+e_3\), giving degree \(24-1=23\).

The sweep found this as the **only failure** among 3,492 flat starts with a positive witness across all 1,057 full-support tops: 3,488 had an eligible positive cover and three first had a detector at length jump three. The proposed folding mechanism occurs at the failure: the commuting \(E_6\) reflections `2132436321432` and `4325436324354` each send \(x\) below \(w\), but their product does not. Both individual endpoints have ambient degree \(33=\ell_{E_6}(w)\); the counterexample is certified by the intrinsic \(F_4\) degrees above.
