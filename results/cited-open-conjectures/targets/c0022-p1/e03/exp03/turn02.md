REPORT:

**The shortened Reed–Muller family gives no counterexample. For every \(t\ge2\), its coset graph fails distance-regularity:** two explicit vertices in the same shell have different numbers of neighbors in the preceding shell.

Write \(s=2^t\) and label coordinates by the nonzero binary vectors of length \(2t+1\), interpreted as integers. Take the cosets represented by supports \(S=\{s,\ldots,2s-1\}\) and \(T=\{1,\ldots,s\}\). Both are at distance \(s\) from zero, but their exact backward-neighbor counts are
\[
c(S)=s(2^{t+1}-1),\qquad c(T)=s.
\]

To see why, the shortened code has minimum weight \(2s\), and its minimum supports are precisely the affine \((t+1)\)-flats avoiding zero. Thus every weight-\(s\) representative is shortest. For a support \(A\) of size \(s\), each *other* shortest representative is \(F\setminus A\) for a minimum support \(F\supset A\): their symmetric difference must have weight at least \(2s\), forcing disjointness. A coordinate leads backward exactly when it belongs to a shortest representative. Now \(S\) is an affine \(t\)-flat. It has \(2^{t+1}-1\) extensions to affine \((t+1)\)-flats, exactly one of which contains zero. In contrast, \(T\) contains \(1,2,3\), whose binary sum is zero, so every affine flat containing \(T\) contains zero.

For \(t=2\), exhaustive BFS on all \(65{,}536\) cosets independently gave diameter \(7\) and backward counts **28 versus 4** in shell 4. The second eigenvalue was \(17\), of multiplicity \(155\). The proposed pairs at distances \(5,6,7\) had exact projection scores
\[
\frac{875}{99}<\frac{21}{2}<\frac{343}{31}.
\]
The same strict ordering holds for every parameter. Writing \(Q_i\) for the proposed **pair** score at \(i\), not a shell-wide score, and \(D=2^{t+1}-1\), exact subtraction gives
\[
Q_D-Q_{D-1}=\frac{2D(3D-1)}{(D+1)(D^2+2D-1)},\qquad
Q_{D-1}-Q_{D-2}=\frac{2D(9D^2-8D-9)}{(D-1)(D+1)(D^2+2D+3)}.
\]
Both gaps are positive for \(D\ge7\). The interior pair therefore loses even before imposing distance-regularity. This rules out the hypothesis, not the endpoint conjecture.
