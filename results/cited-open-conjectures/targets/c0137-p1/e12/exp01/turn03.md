REPORT:

**No pair survived both bounds.** For distinct \(n,m>1\) with \(D=\varphi(n)=\varphi(m)\ge342\), the computation excludes every monic non-cyclotomic irreducible octic divisor of \(\Phi_n+\Phi_m\). This rules out the proposed counterexample mechanism, not higher-degree splits.

For \(342\le D<8192\), the exhaustive sieve found **236,744 unordered pairs**. The exact test \((L^2C)^{12}<2^D\) rejected 234,656. The remaining 2,088 had \(348\le D\le576\). For every one, integral cofactors \(U,V\) of degree \(<D\) were certified to satisfy \(U\Phi_n+V\Phi_m=c\ne0\), and \(h=\|U-V\|_1\) satisfied \(h^{24}<2^D\). The smallest margin \(D-\lceil\log_2(h^{24})\rceil\) was **34**, at \((n,m)=(884,1680)\). To reproduce it, take the unique reduced Bézout cofactors with \(c=1\); they give \(D=384\) and \(h=23915\). No surviving sum required factorization.

The Mahler threshold was also certified exactly. The first four power-sum bounds \((8,8,9,9)\) yielded 4,337 reciprocal octic candidates via Newton identities. Graeffe coefficient inequalities certified \(M(F)^3\ge2\) for 4,172; all remaining 165 factored entirely into cyclotomics. Smyth’s bound covers nonreciprocals. Thus a putative octic would require \(2^D\le M(F)^{3D}\le h^{24}\), contradicting every finite-range Bézout certificate. For \(D\ge8192\), the logged partial-fraction bound gives \((LA)^{24}<2^D\): the endpoint ceilings of \(\log_2 U\) were 255 and 601, both interval growth checks passed, and the tail inequality holds for \(D^{1/3}\ge80\).

Together with the logged lower-degree exclusions, a distinct equal-totient counterexample now requires a monic non-cyclotomic irreducible factor of degree **at least 10**. The evidence supports Nicol’s conjecture but does not prove it.
