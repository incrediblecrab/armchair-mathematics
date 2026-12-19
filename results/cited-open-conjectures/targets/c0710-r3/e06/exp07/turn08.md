REPORT:
**No counterexample at rank 25.** The four-root search gives the bounded result
\[
\max_{a\in\mathbb Z,\;1\le |q|\le 10^{14}} Q(222;q,a)=Q(222;24,1)=24.
\]
The benchmark roots are the 24 integers from 1 through 71 coprime to 6. The next is 73, and \(73^2=1+24\cdot222\) lies exactly one term outside the window.

The modulus bound is contiguous, not sampled. Among 25 ordered roots, the shortest of eight blocks of three gaps has root span \(D\) satisfying \(64D^2\le221q\). Thus \(D\le18{,}582{,}585\) suffices for \(q\le10^{14}\); the search completed through \(18{,}582{,}586\). For each qualifying four-root seed it checked every 222-term window containing it. The paper’s primitive reduction preserves the square hits without increasing the length or modulus.

The search through \(D=28{,}000\) tested seeds at **1,195 distinct moduli** above the earlier cutoff of \(116{,}400{,}000\). The best of those windows had five squares: for \(q=130{,}504{,}920\) and \(a=-14{,}493{,}620{,}231\), the exact `(index, root)` pairs were `(117,27847), (187,99553), (214,115907), (220,119237), (221,119783)`. The final extension from \(D=10{,}060{,}001\) tested 11,401 windows counted with multiplicity; none had more than four squares.

Above \(10^{14}\), a further exact search checked 1,357,798,890 offset pairs with first curvature defect \(wi-bD\le7{,}500\), where \(i,D\) are the first interior and final root offsets and \(b,w\) their progression indices. None reconstructed an admissible seed. That restricted search does **not** extend the contiguous bound. The evidence favors the conjecture at \(N=222\), but does not settle it for unrestricted \(q\) or other \(N\).
