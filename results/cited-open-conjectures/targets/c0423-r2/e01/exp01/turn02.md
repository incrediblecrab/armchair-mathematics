REPORT:
Every integer \(2\le n\le 1{,}000{,}000\) is represented by \(P\): all 999,999 corresponding bits were set. The only clear bit in \([0,1{,}000{,}000]\) was bit 1. This rules out a second omission in the tested range and supports Sun’s conjecture without proving it beyond that range.

The search was exhaustive because \(A(k)-2k^2=k(k+1)/2\ge0\), so \(A(k)\le1{,}000{,}000\) requires \(|k|\le707\). This gave 1,265 distinct values in \(S\) and 373,887 distinct sums \(A(y)+A(z)\) at or below the cutoff. For the excluded value \(n=1\), only \(A(x)=0\) is eligible, and \(S\cap(1-S)=\varnothing\): the least positive value of \(A\) is \(A(-1)=2\).
