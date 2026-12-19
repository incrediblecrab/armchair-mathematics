REPORT:
No counterexample. For \(s=4\) and \(d=-mh^2\), \(m\in\{1,2\}\), the exact search excluded every odd denominator \(100{,}000<q\le3{,}000{,}000{,}000\), with no upper cutoff on nonsquare \(k\). For \(k\le100{,}000\), a reverse search extended the exclusion through \(q=10^{80}\).

The decisive test was that the exact score satisfies
\[
R=\frac{\min(p^4,kq^4)^2}{P^3}
=\frac{p^5}{m^3h^6k^3q^3}
<U:=\frac{q^2}{m^3h^6k^{7/4}}.
\]
I tested 477,448,860 primitive norm pairs for \(m=1\) and 675,214,646 for \(m=2\). Through \(q=3{,}000{,}000\), none of the 27,683,833 enumerated directions gave a square companion with \(k\ge2\). From there through \(3{,}000{,}000{,}000\), only two nonsquare-\(k\) directions even had \(U>2^{-32}\); neither companion was square. Thus **every eligible score in the full denominator interval was at most \(2^{-32}\)**, versus the required \(R>1\).

The largest \(U\) occurred at \((m,a,b,u,v)=(2,737,951,-2013,3068)\), giving \((q,k,h)=(2351971,22877417,8)\). Even before the square test,
\[
U^4=\frac{2351971^8}{2^{12}\,8^{24}\,22877417^7}<2^{-84}.
\]
The required \(p^2=26{,}458{,}634{,}031{,}435{,}243\) lies strictly between \(162661101^2\) and \(162661102^2\).

The reverse search fixed 81,344 primitive multiplier directions and tested 15,056,701 candidate norm pairs with \(3\cdot10^8<q\le10^{80}\). None had \(U>1\) or a square companion. This defect family looks unpromising in the tested ranges; the computation does not establish the universal conjecture.
