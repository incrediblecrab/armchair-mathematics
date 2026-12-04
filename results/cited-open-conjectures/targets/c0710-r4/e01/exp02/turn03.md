REPORT:

**No counterexample among 63,025 distinct \((q,s^2\bmod q)\) classes, for any translate or any \(N\ge6\).** The search covered all prescribed primitive pairs with \(u\le512\), the \(v=2\) family through \(u=20{,}001\), and Pell parameters \(2\le t\le30\).

The closest class was \((u,v)=(3,2)\), **one term short of improving the benchmark**: \(49+120n\) needs 24 terms to reach eight squares, with roots \(7,13,17,23,37,43,47,53\). The benchmark reaches eight in 23 terms. For the priority Pell seed \((q,a)=(840,1)\), the minimum length gap over all translates and all hit counts \(m\ge5\) was **16**. It is attained at \(m=5\): roots \(1,29,41,71,139\) require 24 terms versus eight for the benchmark.

The all-length check compared the shortest block containing \(m\) squares against the benchmark length \(1+(b_m^2-1)/24\), where \(b_m=3m-2\) for odd \(m\) and \(3m-1\) otherwise. With \(H\) roots per period \(q\), only first-period starting roots need checking: shifting both endpoints up by \(q\) increases their squared difference. For \(kH<m\le(k+1)H\), the endpoint roots differ by at least \(kq\), so the block spans at least \(k^2q\) progression steps. In every tested class this bound excludes gaps of 16 or less for all \(k\ge9\); the remaining range was checked by exact integer comparisons. Counts \(m\le4\) cannot beat the benchmark because it already has four squares at \(N=6\).

Only five classes had minimum gaps at most 16: their gaps were \(1,6,15,16,16\). This generator looks unpromising in the tested ranges; the computation does not settle the conjecture.
