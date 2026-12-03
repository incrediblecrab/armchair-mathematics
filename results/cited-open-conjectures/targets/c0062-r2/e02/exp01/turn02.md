REPORT:

**No counterexample exists for \(1\le|\lambda|\le12\) and \(k\in\{2,3\}\).** The exact computation covered all 5,763 dominance pairs \((\lambda,\mu)\) at each \(k\). Of the 861,935 coefficients scanned through degree \(k\,n(\lambda')+n(\mu)\), 700,020 were positive, 161,915 were zero, and none were negative. Every dominated pair gave a monic polynomial with no gaps between its first and last nonzero degrees.

The scan used the Schur Gram matrices to compute \(L_k^{-1}L_H\), then multiplied row \(\lambda\) by \(\prod_{s\in\lambda}[k\,a(s)+\ell(s)+1]_t\) before testing signs. The polynomial tails vanished exactly. As a reproducibility check, for \(\lambda=(5,4,2,1)\) and \(\mu=(3,3,2,2,1,1)\), the \(k=2\) entry has support \([6,56]\) and coefficient \(651{,}920\) at \(t^{40}\); the \(k=3\) entry has support \([9,73]\) and coefficient \(3{,}454{,}987\) at \(t^{40}\).

This rules out the proposed modest-size counterexample at these two \(k\) values. It independently confirms part of the paper’s reported range, but does not prove Conjecture 1.5 in general.
