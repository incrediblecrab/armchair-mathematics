REPORT:
**\(g(D(20,11))=24\).** The six cyclic matching equations have solutions over \(\mathbb F_{11}\), and one gives an explicit 24-cycle. This rules out \((20,11)\) as a counterexample.

**Certificate.** In cyclic order, take nine weights equal to \(1\), followed by \(3,4,6\). Direct summation over cycle matchings gives the coefficient vector \((1,0,0,0,0,0,0)\) modulo 11. Starting with \(h_1=1\) and setting \(h_{i+1}=(f_i h_i)^{-1}\) for \(1\le i<12\) gives
\[
h=(1,1,1,1,1,1,1,1,1,1,4,9).
\]
The seam check is \(6\cdot9\cdot1\equiv-1\pmod{11}\).

Starting at the all-zero edge, apply the 24 coordinate-zero increments \((h,-h)\), alternating left and right, left first. At each move, hold the opposite vertex fixed and solve (1) in increasing coordinate order, setting \(l_1=l_2\) immediately after computing \(l_2\) and keeping \(r_1=0\). Both endpoints returned to zero. The 24 updated side-labeled vertices were distinct, and all \(24\cdot19=456\) incidence residuals vanished, including across the cyclic seam. This gives the upper bound 24 directly from (1); the paper’s lower bound is \(20+4=24\).

The search examined all **1,978,405** normalized fixed blocks. After enforcing the product identities, nonzero weights, and the global minimum-ratio condition, **11,409** completions survived, including **1,199** from singular systems. These are normalized profiles, not counts of inequivalent cycles.
