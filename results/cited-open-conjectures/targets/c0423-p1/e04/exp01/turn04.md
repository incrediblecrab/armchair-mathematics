REPORT:

No counterexample found. The half-turn argument proves that **every positive multiple of \(3\) is represented by \(P\)**, with no size or squarefreeness restriction. For squarefree \(t=20n+2\) divisible by \(3\), the exact search also certified every case through \(n=100{,}000{,}000\).

Call a three-square vector **good** if some coordinate is divisible by \(5\). By Proposition 7.1, a good vector of norm \(t\) certifies representation by \(P\). If \(3\mid n\), then \(t\equiv2\pmod4\), so Legendre’s theorem supplies a three-square vector \(b\). Since \(t\equiv2\pmod3\), exactly one coordinate vanishes modulo \(3\), giving exactly two integral half-turn axes. If \(b\) is not already good, then \(b\equiv2s\pmod5\) for a sign vector \(s\). Only the axis \(\pm s\) keeps it bad: by sign and permutation symmetry, the nonparallel calculation is \(H_{(1,1,-1)}(1,1,1)\equiv(3,3,0)\pmod5\). Thus at least one integral axis succeeds. Exact enumeration modulo \(15\) gave **48** bad residue triples with one successful axis and **48** with two.

For squarefree \(t\) divisible by \(3\), the unique-axis restriction is real. Of the 64 bad residue triples modulo \(15\) with all coordinates nonzero modulo \(3\), **48 escape and 16 stay bad**. The latter are exactly those with \(s_1b_1\equiv s_2b_2\equiv s_3b_3\pmod{15}\), as hypothesized. A counterexample would require **every** vector of norm \(t\) to be one of these trapped types.

To test that condition, write \(n=3k+2\), \(M=t/6=10k+7\), and change coordinate signs to put the unique axis at \((1,1,1)\). The coordinates then agree modulo \(3\) and sum to \(6h\). Setting \(d=(b_1-b_2)/3\) and \(e=(b_2-b_3)/3\) gives
\[
M=2h^2+d^2+de+e^2.
\]
Enumeration modulo \(5\) shows that the half-turn pair has two good endpoints for \(h\equiv0\), none for \(h\equiv\pm1\), and exactly one for \(h\equiv\pm2\). An exact Eisenstein-norm sieve for \(M-2h^2\) found an escaping pair in **21,108,598 of 21,108,600** squarefree cases through the bound. The only exceptions to *escape* were \(n=2\) and \(23\), neither an exception to representation: \(P(0,0,-1)=2\) and \(P(0,-1,-3)=23\).

The largest least \(|h|\) was \(158\), attained only at \(n=73{,}938{,}254\). Its exact certificate is
\[
(29263,-3632,-24683)\ \xrightarrow{H_{(1,1,1)}}\
(-28631,4264,25315),\qquad P(2863,2105,-2958)=73{,}938{,}254.
\]

The evidence favors the conjecture. The half-turns settle \(n\equiv0\pmod3\), give a necessary condition but not an unbounded proof for squarefree \(t\) when \(n\equiv2\pmod3\), and have no integral axis when \(n\equiv1\pmod3\).
