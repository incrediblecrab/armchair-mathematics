REPORT:
No counterexample was found. The search completed **every rank \(2\le r\le12\) and every excess \(0\le E\le24\)**. Across 41,407 consecutive-row minors, all 1,943,902 ordinary coefficients tested at \(2\le k\le\lfloor D/2\rfloor\) were strictly positive. In every minor, the coefficients increased strictly from degree zero to \(\lfloor D/2\rfloor\); symmetry gives the other half.

The Littlewood–Richardson reduction extends this exclusion to **all 2,143,751 ordered row–column pairs** in the range, including shifts and gaps on both sides. Here \(D=\sum I+\sum J\) and \(E=D-r(r-1)\). Each two-sided minor is a nonnegative integer combination of the checked minors of the same rank and degree.

The computation used \(m_n(t)=\prod_{h=1}^n(h+(n+1-h)t)\) from (8.1), with a radix larger than twice an absolute Leibniz coefficient bound so that signed coefficients could be recovered exactly. The smallest coefficient in the requested degrees was **19**, attained at \(I=(0,1)\), \(J=(1,2)\), \(k=2\):
\[
m_1m_3-m_2^2=2+12t+19t^2+12t^3+2t^4.
\]
Thus the partition search rules out a counterexample throughout the specified range. The evidence favors the conjecture but does not settle it for larger rank or excess.
