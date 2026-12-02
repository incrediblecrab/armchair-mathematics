REPORT:
Every integer \(2\le n\le 10^6\) is represented by \(P\). The exact search rules out an isolated gap in this interval; it supports Sun’s conjecture but does not settle it beyond \(10^6\).

With \(A(k)=k(5k+1)/2\), enumerating both signs of \(k\) gave 1,265 distinct values at most \(10^6\). Their pair sums \(A(y)+A(z)\) marked 373,887 distinct integers at most \(10^6\). Shifting this bitset by \(2A(x)\) for each of the 895 eligible \(x\) computes the support of \(P\) exactly, since all summands are nonnegative. At \(|x|\le16\), ten targets remained unmarked; by \(|x|\le32\), all 999,999 targets were marked.

The only gap in \([0,10^6]\) was the excluded value \(1\): only \(x=0\) leaves a nonnegative residual, and that residual is \(1\), whereas the smallest positive \(A(k)\) is \(A(-1)=2\).
