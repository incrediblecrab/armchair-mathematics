REPORT:

No counterexample was found. Across all 12 shapes \(\mu=(3^r,2^s,1^h)\) with \(r=2,3,4\) and \(s,h=2,3\), every dominated \(\lambda\), \(2\le k\le12\), and \(3k\le d<4k\), the exact specialized coefficients were **23,800 positive, 224 zero, and none negative**. Of the zeros, 174 had all four summands zero and 50 arose by cancellation.

The cubic contribution \(F_{d-3k}\) was negative **736 times**, but every one of those totals was positive. The smallest was at \(\mu=(3^2,2^2,1^2)\), \(\lambda=(2^5,1^2)\), \(k=2\), \(d=6\):
\[
A_6+B_4+E_2+F_0=1729-974+112-1=\mathbf{866}.
\]
In contrast, for the same \(\mu,k,d\) and \(\lambda=(2,1^{10})\), the total was \(1-1+0+0=0\). The cubic summand was zero in all 50 cancellation zeros.

I obtained the four layers by solving the Schur Gram system from (2.1) modulo \((q^{48},t^4)\), multiplying by the cell product (1.1), and dividing by \((1-q)^{|\mu|}\). Since \(d<4k\), no omitted \(t\)-layer can affect the total. Specializing \(t=q^2\) **before** constructing the Gram matrix independently reproduced every target through degree 7, including both examples. This rules out the proposed cubic mechanism in the tested range; it supports, but does not prove, Haglund’s conjecture.
