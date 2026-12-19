I don’t know a certified counterexample. The key distinction is that **defect is constant on a right \(W_J\)-coset, but reflection adjacency need not survive passage to maximal representatives**. Indeed, for \(w\in M_J\), the Bruhat lifting property gives \(I_wW_J=I_w\). Thus \(tv\in I_w\) iff \(tvu\in I_w\) for \(u\in W_J\). This lets you move a positive witness to its coset maximum, but not count that maximum as a neighbor without a separate test.

1. **\(B_5\): prune whole tops before testing descent sets.** Billey’s *Pattern avoidance and rational smoothness of Schubert varieties* (1998) is a source of signed-pattern candidates. For an exhaustive scan, there is an exact filter that needs no pattern table:
   \[
   \sum_{v\le w}q_w(v)=2\sum_{v\le w}\ell(v)-\ell(w)|I_w|.
   \]
   Each \(v\) has exactly \(\ell(v)\) downward reflection edges, and each edge contributes twice to total degree. By Deodhar’s inequality every summand is nonnegative, so a zero total discards \(w\) for **every** \(J\). For surviving tops, the proposed \(D=D_R(x)\cap D_R(w)\) test is exact: each positive neighbor must lose at least one descent in \(D\), but it need not be the same descent for all neighbors.

2. **\(E_8/E_7\): test the lift using roots alone.** In Bourbaki’s normalization \((\mu,\mu)=2\), the 57 distinct quotient neighbors of \(\mu\) are \(-\mu\) and the 56 roots \(\nu\) with \((\mu,\nu)=1\). For each such \(\nu\), the unique candidate reflection \(s\) has normal parallel to \(\mu-\nu\). The exact lift test is
   \[
   s\,m(\mu)=m(\nu)
   \quad\Longleftrightarrow\quad
   s(\beta)>0\ \text{for every positive root }\beta\perp\mu .
   \]
   This follows because \(m(\mu)\) sends the positive parabolic roots onto the **negative** roots perpendicular to \(\mu\); the lift stays maximal precisely when those images stay negative. With \(\alpha>0\) the normal root of \(s\), the edge is upward iff \((\alpha,\mu)>0\), since \(\theta\) is dominant. These tests separate the missing-neighbor defect count from actual maximal-representative adjacency without enumerating \(W(E_8)\).

3. **Affine \(A_3\): use a dihedral family for discovery and strong exchange for certification.** Dyer’s *On the “Bruhat graph” of a Coxeter system* (1991) and Eriksson–Eriksson’s *Affine Weyl groups as infinite permutations* (1998) are relevant sources. Concrete seed tops are the maxima of \((r_1r_0)^nW_J\), \(n\in\mathbb Z\), where \(r_k=t_{(1,3+4k)}\); \(r_1r_0\) is a translation in the proposed slice. This is a search suggestion, not a known example. For \(v,vh\in xH\) the left edge label is \(vhv^{-1}\), not \(h\). For the certificate, deleting each position of one reduced word for **every** \(v\le w\) and retaining even nonreduced deletion products gives all downward edges by strong exchange. Reversing those edges gives the complete eligible-neighbor list, with no affine-reflection cutoff.

Neither a bad signed pattern nor two slice maxima certify the statement false; both are ways to prioritize the exact local test.
