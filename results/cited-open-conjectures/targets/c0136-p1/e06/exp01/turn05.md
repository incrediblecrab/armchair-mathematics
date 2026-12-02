REPORT:
**No counterexample at genus 24.** Across all 3,554,345 partitions of 69, every reduced denominator, after stripping factors of 2 and 3, divided \(B\). Their exact LCM was
\[
B=5^{12}7^8 11^4 13^4 17^3 19^2 23^2\cdot29\cdot31\cdot37\cdot41\cdot43\cdot47
=1521912717454979133410194830277873779296875.
\]

The scan is exhaustive because top degree requires \(\sum_i(a_i-1)=69\), with each \(a_i-1\ge1\). For each partition it computed \(X=T_{48}\langle\prod_i\tau_{a_i}\rangle_{24}\) by exact DVV, checked that each division was exact, and recovered the reduced denominator as \(T_{48}/\gcd(T_{48},X)\).

The maximum 5-exponent was 12, attained by 7,214 tuples up to permutation; the maximum 7-exponent was 8, attained by 27,222. An independent exact DVV calculation gave the attaining witnesses
\[
5^{12}\langle\tau_2^{12}\tau_{58}\rangle_{24}\equiv1\pmod5,\qquad
7^8\langle\tau_3^8\tau_{54}\rangle_{24}\equiv1\pmod7.
\]
Thus Conjecture 1.2(iii) holds for every prime \(p\ge5\) at \(g=24\). The computation does not settle other genera.
