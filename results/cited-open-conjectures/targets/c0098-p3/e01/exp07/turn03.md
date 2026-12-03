REPORT:
**No counterexample. Every admissible punctured cyclic-layer set determines at least \(p+2\) directions**, so this family cannot refute the \(p+1\) conjecture. This does not settle the conjecture for other sets.

The exact search covered all 29 primes from 5 through 127, all 80 admissible \((p,m)\) pairs, all 1,440 choices of \(R\), and all 5,784 choices of deletion layer. Multiplication by \(H\) makes deletions within a layer equivalent. Direct normalization of every pair difference agreed with the symmetry and projection counts for \(p\le31\). The closest case was \(p=5\): the five survivors
\[
(2,1,2),\ (2,0,1),\ (3,4,3),\ (3,0,4),\ (3,1,3)
\]
determine exactly **8** directions, not 6 or fewer. Normalizing the first nonzero coordinate to 1 gives
\[
(0,1,0),(0,1,1),(0,1,4),(1,0,1),(1,0,3),(1,1,2),(1,3,1),(1,4,2).
\]
Points 1, 2, 3, and 5 have affine determinant \(3\bmod 5\), certifying nonplanarity.

**Why the bound holds beyond the search.** Write a point as \((z,w)\), with \(z^p=-z\). Since \(r(z_r-1)=z_r+1\), the point \((z_r,c_rh)\) lies on both affine lines
\[
L_h:\ w=(z-1)h,\qquad M_{h/r}:\ w=(z+1)h/r.
\]
Before deletion, each of these lines contains \(d\) selected points. Choose a survivor \(Q_*\) on the deleted point’s \(M\)-line. Since \(m\ge3\), some \(L_h\) contains neither the deleted point nor \(Q_*\). This \(L_h\) retains all \(d\) points, and every \(M_k\) has a survivor off \(L_h\): use \(Q_*\) on the punctured line; every other \(M_k\) is intact and meets \(L_h\) at most once.

Each \(M_k\) spans a plane with \(L_h\): for \(k=h\) the lines are parallel, and otherwise they meet at the trace-zero height \(z=(h+k)/(h-k)\). These \(m\) planes are distinct because different \(M_k\) are skew: their directions differ and a finite intersection would require \(z=-1\), which is not trace-zero. In each plane, joining the chosen off-line survivor to the \(d\) points of \(L_h\) gives \(d\) distinct directions. None is the direction of \(L_h\), the only direction shared by two of the planes. Including that direction gives **\(md+1=p+2\)** after any deletion.
