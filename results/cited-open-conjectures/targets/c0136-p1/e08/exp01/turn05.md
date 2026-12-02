REPORT:

No genus-25 counterexample exists. Of the 5,392,783 partitions tested, exactly 25,573 attained the maximum denominator exponent **12 at 5**, and 160,672 attained the maximum **8 at 7**. None exceeded either prediction.

The scan is exhaustive because top degree requires \(\sum_i(a_i-1)=72\), and each \(a_i-1\) is positive. For every partition, I computed the integer \(X=T_{50}I\) by the full DVV recursion, checking exact division. With \(S\) equal to \(T_{50}\) stripped of factors 2 and 3, the aggregate certificate was \(\gcd(S,X_1,\ldots,X_{5392783})=175=5^2\cdot7\). Thus the stripped denominator LCM is exactly
\[
\frac{S}{175}
=5^{12}7^8 11^5 13^4 17^3 19^2 23^2
  \cdot29\cdot31\cdot37\cdot41\cdot43\cdot47.
\]
Every exponent equals \(\lfloor 50/(p-1)\rfloor\), including zero for every prime \(p\ge53\).

An explicit witness ruling out a deficit at 7 is
\[
\langle\tau_3^8\tau_{57}\rangle_{25}
=\frac{40449332764038407048669094688327}
{96402316989765603232475963397666450401422806614016000000},
\qquad
7^8\langle\tau_3^8\tau_{57}\rangle_{25}\equiv5\pmod7.
\]
The genus-25 excess hypothesis is ruled out; the computation supports, but does not prove, the conjecture in general.
