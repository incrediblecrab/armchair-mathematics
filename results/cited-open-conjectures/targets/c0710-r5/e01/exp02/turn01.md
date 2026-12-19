REPORT:
The progression \(49+120n\) never beats \(1+24n\) for \(N\ge6\). Its only win is at the excluded length \(N=5\): its square indices are \(0,1,2,4\), versus \(0,1,2\) for the benchmark.

The positive roots of \(x^2\equiv49\pmod{120}\) are exactly \(7,13,17,23\pmod{30}\): \(x\) must be odd, not divisible by \(3\), and congruent to \(\pm2\pmod5\). Write \(m=4j+i\), with \(1\le i\le4\). The \(m\)th roots in the two progressions are \(30j+s_i\) and \(12j+t_i\), where \(s=(7,13,17,23)\) and \(t=(1,5,7,11)\). Subtracting their zero-based square indices gives the exact certificate
\[
W_m-b_m
=\frac{(30j+s_i)^2-49}{120}-\frac{(12j+t_i)^2-1}{24}
=\frac{3j^2}{2}+\frac12
\begin{cases}
5j & i=1,\\
3j & i=2,3,\\
j-2 & i=4.
\end{cases}
\]

The only negative gap is \(W_4-b_4=4-5=-1\). At \(m=13\), the candidate already trails by \(78-57=21\) indices, and the gap grows as \(3m^2/32+O(m)\). This fixed family is ruled out; the computation does not decide the conjecture for other progressions.
