REPORT:

**No counterexample among the eight maximal-parabolic actions.** The smallest proportion is \(676499/1461915\), attained at both end nodes of \(F_4(2)\). It exceeds \(89/325\) by exactly \(1380796/7309575\).

| Simple group | Omitted relative node | Verified \(\pi_J(1)=[G:P_J]\) | Missed semisimple classes in the simply connected group | Exact \(\delta(G/P_J)\) |
|---|---:|---:|---:|---:|
| \(F_4(2)\) | 1 or 4 | 69,615 | 8 | \(676499/1461915\) |
| \(F_4(2)\) | 2 or 3 | 3,132,675 | 10 | \(4420532/7309575\) |
| \({}^2E_6(2)\) | 1 | 3,968,055 | 37 | \(268812769/509233725\) |
| \({}^2E_6(2)\) | 2 | 1,178,512,335 | 44 | \(1032029582/1527701175\) |
| \({}^2E_6(2)\) | 3 | 3,535,537,005 | 40 | \(1032029582/1527701175\) |
| \({}^2E_6(2)\) | 4 | 23,108,085 | 34 | \(29541038/53918865\) |

For \({}^2E_6\), relative nodes \(1,2,3,4\) denote the Bourbaki orbits \(\{2\},\{4\},\{3,5\},\{1,6\}\). The two middle actions have equal derangement proportions despite different degrees and different numbers of missed classes. The central subgroup of order three fixes every coset, so passage to the simple quotient preserves the proportions.

**Principal-series calculation.** Label each occurring constituent by the tuple \((\dim\rho,\rho(s_1),\rho(s_3),\rho(s_1s_3))\) of relative Weyl *character* values. These labels distinguish all occurring constituents. Writing each tuple for its corresponding principal-series character, the computed decompositions are
\[
\begin{aligned}
\pi_1={}&1+(2,0,2,0)+(4,2,2,0)+(8,0,4,0)+(9,3,3,1),\\
\pi_2={}&\pi_1+(4,-2,2,0)+(6,0,0,2)+(8,0,4,0)+(8,4,0,0)\\
 &\quad +(9,-3,3,-1)+(9,3,3,1)+(12,0,0,0)+(16,0,0,0).
\end{aligned}
\]
Swapping the second and third entries in each tuple gives \(\pi_4\) from \(\pi_1\) and \(\pi_3\) from \(\pi_2\). The degrees in the table were checked independently against weighted Bruhat indices.

**Exact zero-class certificate.** No ordinary character-table labels were assumed. With \(W\) the *absolute* Weyl group, \(\sigma\) the diagram twist, and \(T_w=\ker(2w\sigma-I)\) on the coroot lattice tensored with \(\mathbb Q/\mathbb Z\), the class sum was evaluated as
\[
\delta(G/P_J)=\frac1{|W|}\sum_{w\in W}
\frac{\#\{t\in T_w:Wt\cap\bigcup_{v\in W_J}T_v=\varnothing\}}{|T_w|},
\]
where \(W_J\) is the absolute Weyl group of the retained Levi.

This counts **all** derangements, not just semisimple ones. For a Jordan decomposition \(g=su\), if \(s\) lies in a rational parabolic \(P\), then \(C(s)\cap P\) is a rational parabolic of the connected centralizer \(C(s)\). Its rational points contain a Sylow \(2\)-subgroup of \(C(s)^F\), so \(u\) can be conjugated into \(P\) while keeping \(s\) fixed. Conversely, if \(su\) fixes a coset then so does its power \(s\). The torus sum gives each semisimple class the mass of its entire Jordan stratum: the number of rational maximal tori in its centralizer equals the number of unipotent elements there.

For the closest action, grouping those missed strata by semisimple-part orders \(7,9,13,15,17,21\) gives the check
\[
\frac8{147}+\frac2{27}+\frac1{13}+\frac2{45}+\frac2{17}+\frac2{21}
=\frac{676499}{1461915}.
\]
Thus these maximal parabolics are excluded as a source of counterexamples; the universal bound remains undecided.
