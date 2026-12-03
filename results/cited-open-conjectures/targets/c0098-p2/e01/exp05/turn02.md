REPORT: The exact minimum for the proposed six-coset family is **\(p+2\)** for every prime \(p=6h+1\). Repeated or collinear ray vertices therefore cannot produce a counterexample in this family. This does not settle the conjecture for arbitrary point sets.

I exhaustively tested all 405,028 normalized nonplanar height tuples across \(p=7,13,19,31,37,43,61\). The respective minima were \(9,15,21,33,39,45,63\). For each minimum in each ray-count class, direct enumeration of all point-pair differences reproduced the coset-computed direction set.

**Why the minimum holds for every \(h\).** Write a normalized direction as \((1,y,z)\). For a secant from an \(s=0\) ray to an \(s=1\) ray, let \(u\) be the ratio of their first coordinates. Then \(y=-u/(1-u)\), so distinct ratios give distinct \(y\), none equal to \(0\) or \(1\). For each \(k\in\{1,2,4,5\}\) and \(u\in C_k\), the two possible heights coincide exactly when
\[
b_0-b_3=u(b_k-b_{k+3}),
\]
with indices modulo six.

- If \(b_0\ne b_3\), at most one ratio per \(C_k\) gives a collision, leaving at least \(8h-4\) cross directions. If the \(s=1\) heights vary, each of \(y=0,1\) contributes at least \(h+2\) more: two unequal ray heights and their \(h\) distinct intermediate secant heights. The total is at least \(10h>p+2\). If the \(s=1\) heights are constant, there are no cross collisions, and the \(8h\) cross directions plus three ray directions already exceed \(p+2\).
- If \(b_0=b_3\) but either \(b_1\ne b_4\) or \(b_2\ne b_5\), that unequal pair gives two heights throughout both associated ratio cosets. This yields at least \(6h\) cross directions, plus one at \(y=0\) and at least \(h+2\) at \(y=1\), again exceeding \(p+2\).

**Sharp certificate.** The remaining nonplanar case has \(b_i=b_{i+3}\) for \(i=0,1,2\) and \(b_1\ne b_2\); take \(b=(0,0,1,0,0,1)\). Its three slope vertices are \((0,0),(1,0),(1,1)\), hence noncollinear. Each ray uses one coset of the order-\(2h\) subgroup \(C_0\cup C_3\). On each of the three triangle sides, the ratios therefore give exactly \(2h\) distinct nonvertex directions. Different sides meet only at vertices, so the exact count is \(3+3(2h)=p+2\), one above the conjectured lower bound.
