REPORT:

No counterexample: **the entire proposed tip-and-edge family is effective**, for arbitrary tip-height sets and with or without the optional axial points. This rules out the deformation, not Corollary 7.10 in general.

The 112 prescribed parameter tuples and the 2,090 full-dimensional tuples in the variant sweep gave the same componentwise minima. In character order \((++,+-,-+,--)\) on \((h,g)\), these were \((6,2,2,0)\) in degree two and \((4,1,1,0)\) in degree three. The boundary zero persists for all \(n\): with \(I=\{0,1\}\), \(b=p=J=0\), and no axial points, the exact \(--\) multiplicity series is
\[
\sum_i\langle\varphi_i,\chi_{--}\rangle t^i
=\frac{2|s|-1}{2}\,t(1+t)^2.
\]
Thus increasing \(n\) leaves this multiplicity unchanged, and moving \(|s|\) above \(1/2\) increases it rather than making it negative.

**Why no untested heights can fail.** Every face \(Q\) of dimension at least two meets some *global* \(G\)-orbit of lattice points in exactly one point. For \(P\) itself, use the origin. For a proper face, write \(x=(u,z)\). If \(Q\) contains no generating point with \(v=0\), it must contain at least three points of the four-point seed orbit. Two form an \(h\)-pair, whose midpoint \((x,v,w)=(x,0,0)\) is integral. Thus in either case \(Q\) contains a lattice point \((x,0,w)\). Its global orbit is \((\pm x,0,\pm w)\), with independent signs. If \(Q\) contains two distinct points of this orbit, they cannot be antipodes: the origin is in the relative interior of \(P\), since every generating orbit averages to zero. The two points therefore share \(x\) or \(w\). Their midpoint is integral, and its own orbit is an antipodal pair meeting \(Q\) exactly once.

The orbit sum for that singleton intersection restricts to a monomial on the face torus. Hence the **actual global invariant linear system** is base-point free there, and Bertini gives generic smoothness on every face of dimension at least two. On an edge of lattice length \(\ell\), setting all global coefficients to one restricts, up to a monomial, to \(1+y+\cdots+y^\ell\), which has simple roots. Edge smoothness and nonzero vertex coefficients therefore also hold generically. There are finitely many faces, so one invariant section meets all these conditions. Theorem 7.7 gives effectiveness without using the disputed Remark 7.8.
