**The Golay construction cannot give a counterexample.** Every admissible triple \((h_6,h_7,h_8)\) gives a dual Chow polynomial with five distinct negative roots. One rational test point certifies the entire family. For the rigidity and Pappus families, I know useful classical constructions and checks, but not a result deciding their dual Chow roots.

**1. Golay octads and paving matroids.** The classical input is the Witt design \(S(5,8,24)\) on the extended binary Golay octads; MacWilliams and Sloane’s *The Theory of Error-Correcting Codes* is a pre-paper reference. Since distinct octads share no five-subset, the polynomial calculation depends only on the three block counts, not on lexicographic order.

Here is an exact certificate derived from the definitions, rather than attributed to the literature. Write \(H^*(x)=(1+x)^5G(x/(1+x)^2)\), with \(G(z)=\gamma_0+\gamma_1z+\gamma_2z^2\). The coefficients are
\[
\begin{aligned}
(\gamma_0,\gamma_1,\gamma_2)
={}&(33649,994498,1767019)\\
&-h_6(1,52,136)-h_7(6,270,634)-h_8(21,862,1895).
\end{aligned}
\]
In particular,
\[
16G(-1/4)=-1672589+56h_6+350h_7+1217h_8
\le -1672589+1217\cdot759=-748886.
\]
Also \(G(0)\ge17710\) and \(\gamma_2\ge328714\). Thus \(G\) has one root on each side of \(-1/4\), both negative. Each lifts to two distinct negative reciprocal roots of \(H^*\); the fifth root is \(-1\).

To reproduce the coefficients by the incidence inverse, put \(m=\mu^{\mathrm{sgn}}\), and on an interval of rank \(d\ge2\) put \(W_{FG}=m_{FG}(x+\cdots+x^{d-1})\), with \(W=0\) otherwise. The twisted kernel is \(m^{\mathrm{rev}}\zeta^{\mathrm{sgn}}\), so the defining inverse gives \(H^*=m(\delta-W)^{-1}\), where \(\delta\) is the incidence identity. For \(0\le i\le4\), let \(p_i=\sum_{\operatorname{rk}F=i}m_{F,\hat1}\). A retained \(s\)-block contains \(\binom{s}{i}\) such flats, and contracting any one of them replaces \(\binom{s-i}{5-i}\) ordinary hyperplanes by one. Möbius recursion gives
\[
p_i=\binom{24}{i}\binom{23-i}{5-i}
-\sum_{s=6}^8h_s\binom{s}{i}\binom{s-i-1}{5-i}.
\]
All lower intervals ending in ranks \(0\) through \(4\) are Boolean. Expanding \(m(\delta+W+W^2)\) through degree two therefore gives
\[
\gamma_0=p_0,\qquad
\gamma_1=p_1+p_2+p_3+p_4-4p_0,\qquad
\gamma_2=3p_0-2p_1-p_2+2p_3+8p_4.
\]

**2. Braced rigidity matroids.** Laman’s planar rigidity theorem gives the exact independence oracle; the Jacobs–Hendrickson pebble game is a classical alternative implementation. There is a small exact check that distinguishes the first two test cases *before* computing flats: **the three-brace star has six six-edge circuits, while the matching has two**. A six-edge Laman circuit must be a \(K_4\). The star graph is a \(K_5\) and a \(K_4\) sharing an edge, giving \(\binom54+1=6\); the matching has only the two original \(K_4\)’s. For the subsequent path count, Björner’s EL-labeling of geometric lattices gives an independent check: the number of entirely descending paths on each interval must equal its absolute Möbius number.

**3. Pappus versus non-Pappus.** The relevant classical operations are circuit-hyperplane relaxation, parallel extension, and duality, as treated in Oxley’s *Matroid Theory*. Relax \(789\) **before** making the parallel copies: afterward the change is generally not a single circuit-hyperplane relaxation, and exactly \(abc\) bases differ. Use the abstract rank oracle for both versions; ordinary field coordinates cannot realize the non-Pappus matroid.

For an exact incidence-inverse check on the compressed lattice, fix actual endpoints \(F\subseteq G\) of types \(f,g\). The multiplicity of an intermediate flat type \(w\) is \(\prod_i\binom{g_i-f_i}{w_i-f_i}\), not the unrestricted number of flats of type \(w\) below \(G\). This lets the defining inverse run on the same small type space. A square-free Sturm count then tests each polynomial separately; failure of a common interlacer alone would not refute the conjecture.
