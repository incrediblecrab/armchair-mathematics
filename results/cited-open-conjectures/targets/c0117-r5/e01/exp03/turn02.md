REPORT:

The upper-edge hypothesis is ruled out: the target coefficient is **strictly positive on all 77 proposed rays**, for every integer \(n\ge 2h\). Its exact minimum is **19**, attained at \((h,m,n,d)=(2,4,4,6)\), where \([x^6](P_3P_5-P_4^2)=126-107=19\).

For each \((h,m)\), I computed \(C(n)=[x^{m+n-h}](P_{m-1}P_{n+1}-P_mP_n)\) at \(n=2h,\ldots,4h\), using squared hook-length dimensions summed only over admissible shapes. In this range and beyond, \(C\) has degree \(2h-1\), so for every integer \(t\ge0\),
\[
C(2h+t)=\sum_{j=0}^{2h-1}\Delta^j C(2h)\binom{t}{j}.
\]
**All 1,298 forward differences** of orders \(0\) through \(2h-1\) were strictly positive. Thus each ray starts positive and increases strictly; the certificate covers unbounded \(n\), not just the interpolation points. For example, the minimizing ray has Newton coefficients \((19,45,38,12)\).

This supports Conjecture 1.3 on the specified family but does not settle it outside that family.
