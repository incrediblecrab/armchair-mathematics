REPORT:
No counterexample occurs in the proposed family. For both \(p=97\) and \(p=353\), at every \(8193\le n\le8320\), the empty mask was the **only** mask whose first two window sums vanished modulo \(1{,}000{,}000{,}007\). Thus no nonconstant profile survived for integer checking.

With \(N=n-3\), the search computed \(S_h=\sum_{j=0}^{N}(-1)^j\binom Nj F(j+h)\) for \(h=0,1,2,3\) modulo that prime. It covered all \(2^{32}-1\) nonempty unions of the index-32 multiplicative cosets at each of the 256 pairs \((n,p)\), with \(F(0)=0\) and no reflection restriction. As a reproducibility check, at \(n=8193\), selecting only the coset of \(1\) gave the first two residues \((266547936,214300726)\) for \(p=97\) and \((297091649,527429224)\) for \(p=353\).

A deficit of at least four would mean \(\deg q_F<N\), forcing every order-\(N\) finite difference to vanish over the integers. One nonzero modular window therefore excludes a profile exactly. This rules out the hypothesis throughout the tested range, but does not settle the conjecture for other profiles.
