REPORT:

**No counterexample: every signing of the pinned five-crown has ten distinct, strictly negative dual Chow zeros.** Switching the nine edges of a spanning tree to positive reduces the \(2^{20}\) edge signings to \(2^{11}=2048\). Simultaneous permutations of the indices fixing \(0\) reduce these to 114 orbits; all 114 were tested. This exhausts the proposed family, not Conjecture 7.3 in general.

**Exact root certificate.** Write \(H^*(x)=(1+x)^{10}G(x/(1+x)^2)\). Every representative gave a quintic \(G\) with positive leading and constant coefficients. At the four common separators
\[
-1,\quad -1/2,\quad -1/7,\quad -1/35,
\]
the signs of \(G\) were respectively \(+,-,+,-\). For a separator \(a/b\) in lowest terms, the minima of \(b^5|G(a/b)|\) over all 114 representatives were respectively
\[
380081747,\quad 776370040,\quad 3641765135,\quad 217096502867.
\]
Together with the signs at \(-\infty\) and \(0\), this isolates five distinct negative roots of every \(G\). Each such root \(t\) gives two distinct negative reciprocal roots of \(H^*\) via \(tx^2+(2t-1)x+t=0\).

**Reproducible checkpoints.** For the signing negative exactly on \(j=i+1\bmod 5\), the lattice bottom is empty and the bottom-to-top polynomial has ascending gamma coefficients
\[
G=(22359,\ 17253613,\ 672147208,\ 4369027793,\ 5353460330,\ 629251129).
\]
For the all-positive control, the bottom is the singleton pin, not the empty set, and
\[
G=(7983,\ 5954221,\ 233754721,\ 1543481638,\ 1926775922,\ 231021020).
\]

For each signing I computed \(R(S)=|S|-b(E\setminus S)\) on every mask. Over \(\mathbb F_3\), the constraints on the complement have exactly \(3^b\) potential assignments: each balanced unpinned component contributes one free potential, and every other component is forced to zero. I formed the flats by rank closure and computed \(H^*_{\widehat0,\widehat1}\) by incidence inversion: for \(d=\rho(F,J)\), set \(A_{FJ}=(-1)^d(1+x+\cdots+x^d)\) and \(D_{FJ}=(-x)^d\); then \(H^*=A^{-1}D\) by Propositions 4.6–4.7. The constant term was independently checked against the signed Möbius number after removing dual loops.
