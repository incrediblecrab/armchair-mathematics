REPORT:

**This family cannot yield a counterexample.** For every period, bag-size sequence, and interface pattern, \(S\ge p/2\). Hence \(R=2qS\ge qp=\mathrm{rad}\). All-singleton bags attain equality.

The certificate uses the paper’s proved bound \(2R\ge\mathrm{diam}\) (Proposition 20(e)). Form an open chain \(H_k\) with bags \(0,\ldots,kp\), using the periodic interfaces but no wraparound. Its exact edge sum is
\[
R(H_k)=kS+\bigl(R(H_1)-S\bigr).
\]
Indeed, only the first and last bags have degrees different from their periodic degrees, so the same two endpoint corrections occur for every \(k\). Any path between the end bags crosses at least \(kp\) interfaces. Thus
\[
k(p/2-S)\le R(H_1)-S \qquad\text{for every }k\ge1.
\]
The right side is independent of \(k\), ruling out \(S<p/2\).

As a finite exact check, for \(p=3\), \(s_i\in\{1,2\}\), and all interface bits, **8 of 64** labelled choices give equality (all bags singleton); the other **56** are strict. The smallest strict value is \(S=\tfrac13+\tfrac4{\sqrt6}<2\), from one doubled bag: per period, four edges have degree pair \((2,3)\) and one has \((3,3)\). With two doubled bags, \(S\ge 4/\sqrt{12}+3/3>2\); with three, \(S\ge9/4\). The general conjecture remains undecided by this test.
