REPORT:

**\(Q(55)=Q(55;24,1)=12\). No counterexample exists at \(N=55\).** The boundary-pattern hypothesis succeeds: all eight ordered patterns are excluded for a nonzero step. The benchmark hits occur at indices
\[
0,1,2,5,7,12,15,22,26,35,40,51,
\]
with respective roots \(1,5,7,11,13,17,19,23,25,29,31,35\).

**Reduction to five cases.** After primitive reduction and reversal, take \(q>0\). A progression containing zero has at most \(1+\lfloor\sqrt{54}\rfloor=8\) hits. For \(q\le168\), thirteen hits starting at \(w^2\) require \(24w+144\le54q\). Exact integer-square tests on all **31,042** such \((q,w)\) gave a maximum of 12. For primitive \(q>168\), González-Jiménez–Xarles Table 2 bounds every 51-term window by ten hits. Applying this bound to all five windows, using the 54-term exclusion and the impossibility of four consecutive squares, leaves eight boundary patterns, or five up to reflection:

| Required indices, up to reflection | Genus-two Jacobian rank bound | Simultaneous-square certificate |
|---|---:|---|
| \(0,1,2,51,52,54\) | \(\le3\) | Rank-zero quartet \(0,2,52,54\) |
| \(0,1,3,51,52,54\) | \(=2\) | Rank-zero cover over \(\mathbb Q(\sqrt{17})\) |
| \(0,1,2,51,53,54\) | \(=3\) | Rank-one cover over \(\mathbb Q(\sqrt{-2})\) |
| \(0,1,3,51,53,54\) | \(\le2\) | Rank-zero quartet \(1,3,51,53\) |
| \(0,1,2,52,53,54\) | \(\le3\) | Rank-zero quartet \(0,2,52,54\) |

The two quartet certificates use \(y^2=x(x+1)(x+v^2)\), with \(v=26,25\), respectively. In each case full 2-descent gave rank bound \(10-8-2=0\), and good reduction modulo 7 gave eight points. The eight trivial points exhaust the quartet by Lemma 7 of González-Jiménez–Xarles.

**The rank-two case.** Write \(r_i^2=a+iq\), \(s=r_{51}/r_3>0\), and \(D=\sqrt{17}\). The six square conditions force \((5-s)(7s+1)\) to have rational squareclass 2. They also force \((s+D)(Ds-1)\) to be a square in \(\mathbb Q(D)\): the norm calculation leaves classes 1 and 2, and the only locally admissible ratios modulo 13 are \(s=\pm1\), both excluding class 2. The exact pullback therefore gives a point on
\[
Y^2=X\left(X-\frac{13+3D}{2}\right)
       \left(X-\frac{-149+3D}{2}\right),\qquad
X=(-14-6D)\frac{5-s}{7s+1}.
\]
The two isogeny-descent image bounds were 4 and 1, giving rank zero. Good reductions above 13 and 19 had orders 8 and 16; eight global points were enumerated. Inverting their abscissae gave just two positive rational possibilities, **\(s=1,5\)**. The latter fails \(17-s^2\ge0\); the former forces \(q=0\).

**The rank-three case.** Set \(D=\sqrt{-2}\) and \(s=\pm r_{51}/r_0\). Local squareclass tests left twists 3 and 6 for \((7+Ds)(s+5D)\); changing the sign of \(s\) interchanges them, so choose twist 3. The resulting cover is
\[
Y^2=X(X^2-631DX-199121),\qquad
X=\frac{901}{2}\frac{7+Ds}{s-5D}.
\]
The two isogeny-descent images were bounded by \(\{-689,-53,1,13\}\) and \(\{-1,1\}\), giving rank at most one.

Here the finite sieve and the local certificate do different jobs. On the common quartet curve \(y^2=x(x+4)(x+2601)\), take \(T=(102,5406)\) and \(G=(-726,31350)\). Up to negation, the quartet point is \(T+2nG\) in the required reductions. At 821 and 491 the allowed residues of \(n\bmod 33\) intersected only at zero. Since \(2G\) reduces to the identity modulo 11, this forces \(s^2\equiv1\pmod{121}\); twist 3 selects \(s\equiv-1\pmod{121}\). **The sieve alone does not exclude other rational slopes.**

At \(s=-1\), the cover point is
\[
P_0=(53/2+318D,\;689/2+1219D/4).
\]
At the two places above 11, its logarithms divided by 11 reduce to \((7,6)\), and the derivatives along the \(s\)-disc reduce to \((2,4)\). Rank at most one forces collinearity with the logarithm of \(P_0\). Opposite local signs are impossible since \(2\cdot7\cdot6\not\equiv0\pmod{11}\). For equal signs, a distinct \(s\) in the disc would require the tangent determinant to vanish, whereas \(7\cdot4-6\cdot2\equiv5\pmod{11}\). Thus **\(s=-1\)** is the only possibility, again forcing \(q=0\).

These certificates exclude the required **simultaneous square hits**; they do not claim a complete rational-point list for the weaker genus-two product-square curves. The result extends the equality through \(N=55\), not to all \(N\ge6\).
