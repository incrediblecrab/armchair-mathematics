REPORT:
**\(D(28,5)\) has girth exactly 32.** The hypothesis that no 16-move half has the required diagonal coefficients is false; this parameter is not a counterexample to Conjecture 1.

An explicit 32-cycle has increment word \((h,-h)\) over \(\mathbb F_5\), with no reversal, where
\[
h=(1,1,1,1,1,1,1,3,1,4,3,4,3,1,3,2).
\]
To reconstruct it, start at the all-zero edge and alternately add the next increment to \(l_0\) or \(r_0\), left first. Hold the opposite endpoint fixed and solve (1) for the changed endpoint in order \(i=2,\ldots,28\), setting \(l_1=l_2\) immediately after computing \(l_2\) and keeping \(r_1=0\). Both endpoints returned to zero. The cyclic vertex list contained **32 distinct side-labeled vertices**, and all \(32\cdot27=864\) incidence residuals vanished, including those on the wraparound edge. This certifies a 32-cycle directly from (1); the paper’s lower bound \(g_{28}=32\) gives equality.

The exact search tested all \(4^{14}=268{,}435{,}456\) halves normalized to begin with \((1,1)\). After the successive diagonal tests at degrees \(2,4,\ldots,14\), the survivor counts were \(53{,}680{,}552;\ 10{,}729{,}360;\ 2{,}146{,}168;\ 427{,}440;\ 85{,}952;\ 17{,}760;\ 2{,}240\). Each final survivor had a different 14-move prefix. For the displayed witness, the exact diagonal difference was \(A_{11}-A_{22}=2z^{16}\).
