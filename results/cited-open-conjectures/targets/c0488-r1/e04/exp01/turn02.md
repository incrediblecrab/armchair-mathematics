REPORT:

**The no-quadric hypothesis holds.** If \(Y\) lies in a reduced four-cubic intersection in \(\mathbb P^4\), has length at most \(35\), and lies on a quadric, then \(g_Y(4)=|Y|-h_Y(4)\le4\). The cutoff is sharp: a 36-point example has \(g_Y(4)=5\). This rules out the quadric route to a counterexample, not the case where \(Y\) lies on no quadric.

**Linkage bounds.** For residual schemes \(U,V\) in a zero-dimensional complete intersection \(T\) of degrees \(d_i\), the reversed Hilbert-vector identity gives
\[
g_U(k)=h_T(j)-h_V(j),\qquad j=\sum_i(d_i-1)-1-k.
\]
This uses scheme lengths, not support sizes. For two coprime quadrics through \(Y\), extend them by cubics to a \((2,2,3,3)\) intersection. Its length is \(36\), so the residual is nonempty and \(g_Y(4)\le h_T(1)-1=4\). For two independent quadrics sharing a linear factor, split the reduced \(Y\) into the points on its hyperplane and those off it in a plane. Multiplication by the common factor bounds \(g_Y(4)\) by the sum of the two deficiencies in degrees \(4\) and \(3\). Linking inside \((3,3,3)\) and \((3,3)\) bounds these by \(4\) and \(1\), respectively. Equality in either requires an empty residual, so attaining \(5\) needs \(27+9=36\) points.

**One quadric suffices.** Link \(Y\) in a \((2,3,3,3)\) intersection \(T\) of length \(54\). If \(g_Y(4)\ge5\), its residual \(D\) satisfies
\[
\ell(D)\ge19,\qquad h_D(2)=h_T(2)-g_Y(4)\le14-5=9.
\]
Thus at least six independent quadrics contain \(D\). Its cubic system has finite base locus: it contains the three defining cubics of \(T\) and all linear multiples of its quadric. If three quadrics form a regular sequence, extend them by a cubic and link \(D\) to \(E\) in a \((2,2,2,3)\) intersection. Then \(\ell(E)\le24-19=5\), but \(g_E(2)=12-h_D(2)\ge3\). This contradicts \(h_E(2)\ge\min(3,\ell(E))\), valid also for nonreduced \(E\).

**The remaining height-at-most-two case is impossible.** If \(D\) lies in a hyperplane, at least one of its six quadrics is not a multiple of that hyperplane. Inside it, extend the restricted quadric by two cubics: this gives \(\ell(D)\le2\cdot3\cdot3=18\).

Otherwise take the Artinian reduction \(A\) by a general linear form missing \(T\). The six quadrics remain independent: a multiple of the reducing form could vanish on \(D\) only if its linear cofactor did. Their common locus in the reducing \(\mathbb P^3\) contains a curve, since before reduction it had dimension at least two. It must contain a line: an integral curve other than a line imposes at least five conditions on quadrics. Indeed, three independent linear restrictions map it rationally to a nonlinear plane curve, which lies on at most one independent conic. That would leave at most \(10-5=5\) quadrics.

Write the line ideal as \(P=(x,y)\), and let \(M=PA\). Since \(\dim P_2=7\) and six independent elements vanish in \(A\), \(\dim M_2\le1\). Also \(\ell(A/M)\le9\), because the basepoint-free cubics after reduction restrict to a system containing two coprime cubics on the line. If \(M_2=0\), then \(\ell(M)\le2\). Otherwise choose \(a=x\) or \(y\) with \(A_1a=M_2\). Then \(M/(a)\) has length at most one, concentrated in degree one. The shifted ideal \((a)(1)\cong A/\operatorname{Ann}(a)\) has embedding dimension one and length at most three: the cubic system induces a nonzero cubic in its one-variable presentation. Consequently
\[
\ell(D)=\ell(A)\le9+1+3=13<19.
\]
No step requires \(D\) to be reduced.

**Exact cutoff check.** In the rational grid \([1:x:y:z:w]\) with coordinates in \(\{0,1,2\}\), take \(Y\) with \(x,y\in\{0,1\}\). Exact evaluation ranks give \((|Y|,h_Y(4),g_Y(4))=(36,31,5)\); deleting \((1,1,2,2)\) gives \((35,31,4)\). The complements have respectively **45 points and nine independent cubics**, versus **46 points and only eight**. The paper’s sixth tuple is \((1,2,0,0,0)\), giving \(H'_6=27+18=45\): the first complement attains the conjectured value, and the second does not violate it.
