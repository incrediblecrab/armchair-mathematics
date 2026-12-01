REPORT:

**No counterexample: every one of the \(2^{28}\) ordered mask pairs in H2 has eight distinct negative dual Chow zeros.** The 3,969 attainable ordered count tuples produced 2,016 distinct gamma quartics. Every quartic had square-free degree \(4\) and exact Sturm variations \((V(-\infty),V(0))=(4,0)\). This exhausts H2 and supports Conjecture 7.3 without settling it.

**Exact polynomial for every mask pair.** Let \((t,a)\) and \((u,b)\) count forbidden five-sets through and avoiding \(0\) on the left and right, respectively. Sum the rows below with the indicated multipliers to obtain the ascending coefficients of \(g(z)\). Then \(H^*(x)=(1+x)^8g(x/(1+x)^2)\).

| Multiplier | \(1\) | \(z\) | \(z^2\) | \(z^3\) | \(z^4\) |
|---|---:|---:|---:|---:|---:|
| \(1\) | 3675 | 1117549 | 19084933 | 43824154 | 8194025 |
| \(t+u\) | −35 | −12339 | −236101 | −597170 | −121648 |
| \(a+b\) | −70 | −29905 | −573495 | −1413430 | −278320 |
| \(tu\) | 0 | 7 | 699 | 3986 | 1385 |
| \(tb+au\) | 1 | 434 | 8721 | 22634 | 4696 |
| \(ab\) | 1 | 720 | 16377 | 44703 | 9481 |

I computed the nine seeds by counting flat flags and applying Theorem 4.9, using \(\{0,1,2,7,8\}\) and \(\{1,2,3,4,8\}\) as the two singleton representatives. The interpolation is exact: testing flatness relative to the next flag member by inclusion–exclusion inserts only intermediate subsets, so each side still sees a chain. The projected eligible defects form an antichain; hence each chain contribution depends on at most one mask bit per side. Relabeling while fixing \(0\) makes the singleton and mixed coefficients depend only on defect type. As an independent check, with all defects selected on both sides, ranks computed directly from 2-sum bases and the subflat recursion gave \(H^*\) with ascending coefficients
\[
(2407,\ 648553,\ 13740079,\ 70507401,\ 118615525,\ 70507401,\ 13740079,\ 648553,\ 2407).
\]

**The interactions are genuine, but all four roots stay separated by the same cuts.** Over the entire sweep, the coordinatewise minima of
\[
\bigl([z^4]g,\;-g(-1),\;3^4g(-1/3),\;-16^4g(-1/16),\;g(0)\bigr)
\]
were \((3788589,8286950,12027996,143885495,2407)\). Their strict positivity certifies one gamma root in each interval cut out by \(-\infty,-1,-1/3,-1/16,0\). Each such root \(z\) gives two distinct negative reciprocal Chow roots, since \(x+x^{-1}=1/z-2<-2\).
