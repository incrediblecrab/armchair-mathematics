REPORT:

**Three deletions suffice to refute alternating-word maximality.** The first win on the requested \(k=3\) grid is at \(m=32\): the received word \(y=(01)^{16}(10)^{16}\) has strictly greater posterior entropy than \(A_{64}=(01)^{32}\).

For each word, I inserted both bits in every gap for \(k\) rounds, aggregating identical results. Dividing each final path count by \(k!\) gives its embedding multiplicity \(t\), since the \(k\) omitted positions can be inserted in any order. With \(h(t)\) the resulting histogram and \(Q=\prod_t t^{t h(t)}\), the **cancelled certificate** is
\[
\frac{Q(y)}{Q(A_{64})}
=\frac{3^{28089}5^{75}11^{4158}13^{65}17^{4352}67^{134}}
       {2^{76566}43^{258}}.
\]
The numerator has **77,921 bits** and the denominator **77,966 bits**, so the ratio is strictly below one by integer comparison. Both histograms have total embedding weight \(Z=8\binom{67}{3}=383240\). By (3), the entropy gain is exactly \(\log_2(Q(A_{64})/Q(y))/383240\), approximately \(0.000118674\) bits. The midpoint double lost at \(m=2,4,8,16\) and won at \(m=32,64\).

**Four deletions give a shorter counterexample.** The midpoint double lost for every \(1\le m\le11\) and won for every \(12\le m\le16\). The first winner is \(y=(01)^6(10)^6\), against \(A_{24}=(01)^{12}\), with cancelled certificate
\[
\frac{Q(y)}{Q(A_{24})}
=\frac{3^{62466}5^{4245}7^{10220}13^{14235}17^{102}19^{722}193^{193}}
       {2^{58060}23^{20700}31^{1953}47^{4136}71^{1704}73^{146}}.
\]
The numerator has **195,180 bits** and the denominator **195,730 bits**.

The \(k=3\) example disproves the deletion part of Conjecture 6.2. It does not contradict the historical statement that earlier authors *described* the conjecture, or address constant-word minimality.
