REPORT:

No counterexample exists at \(N=57\) in the tested family of primitive progressions: \(q=PC>10^6\), where \(P\) is an odd prime power, \(\gcd(P,C)=1\), and \(C\le 10000P\). The benchmark \(Q(57;24,1)=12\); a counterexample needs 13 hits.

The search is exhaustive without an imposed upper bound on \(q\). Of 13 positive roots, seven must agree modulo \(P\). Among those seven, one of the triples in positions \(1,2,3\), \(3,4,5\), or \(5,6,7\) spans at most \(\lfloor56/3\rfloor=18\) indices. Writing its roots as \(x,x+kP,x+lP\) at offsets \(0,i,j\) gives
\[
\frac PC=\frac{kj-li}{kl(l-k)},\qquad l^2<jC/P\le10000j.
\]
Reducing the fraction therefore recovers the actual coprime factors \(P,C\).

The enumeration found **79,680 primitive integral triples** across **74,493 distinct moduli**. Of the triples, 79,403 had a best containing window with three hits and 277 had one with four. None of the **3,425,763** triple–window incidences had five or more. The subfamily \(C=120R\), with \(R\le P\) a power of a different prime greater than 5, yielded no qualifying triple.

An exact four-hit example is \(a=-18{,}939{,}959\), \(q=1{,}004{,}640\): its complete zero-based index/root list is \((27,2861),(34,3901),(39,4499),(56,6109)\). Four is the maximum **among windows containing a reconstructed triple**, not necessarily among all windows in the family. The mandatory-triple argument excludes 13 throughout the family; the conjecture outside this scope remains unresolved.
