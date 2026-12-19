REPORT:

**No counterexample.** The prime-cycle hypothesis holds for every \(n\ge8\), and its exact minimum occurs at \(n=12\). There, precisely \(67{,}747{,}328\) of the \(239{,}500{,}800\) elements of \(A_{12}\) have a power that is a single \(p\)-cycle for some prime \(p\le9\). The proportion is
\[
\frac{12029}{42525}=\frac{89}{325}+\frac{4988}{552825}.
\]
This is an exact **witness proportion**, not an exact derangement proportion. By Jordan’s theorem, no proper subgroup primitive on the natural letters contains such a \(p\)-cycle. Hence no conjugate of such a subgroup contains a witnessed element, so every witnessed element is a derangement in the coset action.

The certificates cover all degrees \(n\ge8\):

| Natural degree \(n\) | Certified witness proportion | Method |
|---|---:|---|
| \(8\)–\(195\) | \(\ge12029/42525\) | Exact all-prime count; minimum at \(12\) |
| \(196\)–\(999\) | \(>318/1000\) | Parity-refined Bonferroni bound; minimum bound at \(203\) |
| \(1000\)–\(999999\) | \(\ge351680/10^6\) | Integer-rounded prime sums |
| \(n\ge10^6\) | \(>359/1000\) | Explicit prime-reciprocal bounds |

For the exact count, an even cycle type with multiplicities \(m_j\) contributes \(2/\prod_j j^{m_j}m_j!\) once if some prime \(p\le n-3\) satisfies \(m_p=1\) and \(m_{kp}=0\) for every \(k\ge2\). This is precisely the condition that powering can isolate a single \(p\)-cycle.

For larger degrees, put \(P=\{p\text{ prime}:\sqrt n<p\le(n-2)/2\}\) and \(S=\sum_{p\in P}1/p\). Marking prime cycles gives the lower bound \(S-S^2/2-C\), where \(C\) counts expected ordered pairs of distinct cycles of lengths \(p,kp\). For the second row, each admissible pair contributes \(1/(kp^2)\) when at least two letters remain; otherwise it contributes \(2/(kp^2)\) for odd \(k\) and zero for even \(k\). For the last two rows, \(C\le2\sum_{p\in P}H_{\lfloor n/p\rfloor}/p^2\). The finite computation rounded reciprocals outward at scale \(10^{12}\). For \(n\ge10^6\), the Rosser–Schoenfeld reciprocal-prime bounds give \(137/252<S<7/9\), while \(C\le2H_{\lfloor\sqrt n\rfloor}/\lfloor\sqrt n\rfloor<16/1000\). Thus the bound exceeds \(3/8-16/1000=359/1000\).

**The only witness exceptions are \(n=5,6,7\)**, with proportions \(0,1/9,1/9\). Exhaustive subgroup enumeration resolves them: the inclusion-maximal proper natural-letter primitive stabilizers have orders \(10,60,168\), respectively. Summing the sizes of the \(A_n\)-classes missing from each stabilizer gives exact coset derangement proportions \(20/60=1/3\), \(130/360=13/36\), and \(784/2520=14/45\). All exceed the target.

Together with the previously established subset and equal-block bounds, this excludes **every transitive action of a simple alternating group** as a counterexample. It does not settle Question 2.24 for other finite simple groups.
