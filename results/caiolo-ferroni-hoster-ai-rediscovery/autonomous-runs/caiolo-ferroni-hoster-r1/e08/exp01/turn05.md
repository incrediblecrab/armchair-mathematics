REPORT:

**No counterexample exists in the proposed five-block family through rank 18.** For both intersecting and disjoint \(e,d\), every tested profile has exactly \(r-1\) **distinct negative zeros** for **every** admissible block-size vector. In particular, \(n_5\) can vary independently and without bound. This rules out the hypothesis in the requested rank range; it does not prove Conjecture 7.3 in general.

I fixed \(e=34\), took \(d=13,12\), and exhausted all nonnegative \(u\) with \(r=8p+\sum_i u_i\le18\). This gives 2,032 labelled parameter choices, or 1,360 computations after using the swaps within each distinguished pair in the disjoint case.

**Exact root certificates.** Write \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\) and \(m=\lfloor(r-1)/2\rfloor\). In each row below, \(G(0)>0\), the leading coefficient of \(G\) is positive, and the signs of \(G(-2^k)\) at the listed exponents alternate starting with minus. The same separators work for every size vector and both orientations.

| Rank | Profiles checked, \(p=1\) | Profiles checked, \(p=2\) | Separator exponents \(k\), in order |
|---:|---:|---:|:---|
| 8 | 2 | — | \(-6,-2\) |
| 9 | 6 | — | \(-7,-3,-1\) |
| 10 | 15 | — | \(-8,-4,-2\) |
| 11 | 28 | — | \(-9,-5,-2,0\) |
| 12 | 49 | — | \(-10,-5,-3,-1\) |
| 13 | 76 | — | \(-11,-6,-3,-2,0\) |
| 14 | 114 | — | \(-12,-7,-4,-2,0\) |
| 15 | 160 | — | \(-13,-7,-4,-3,-1,1\) |
| 16 | 220 | 2 | \(-14,-8,-5,-3,-2,0\) |
| 17 | 290 | 6 | \(-15,-9,-5,-4,-2,-1,1\) |
| 18 | 377 | 15 | \(-16,-9,-6,-4,-2,-1,0\) |

**Why the computation covers unbounded sizes.** I used the flat-incidence recurrence \(H^*=A^{-1}Z(-x)\), with \(A_{ST}=(-1)^\delta(1+x+\cdots+x^\delta)\), \(Z(y)_{ST}=y^\delta\), and \(\delta=\operatorname{rk}(T)-\operatorname{rk}(S)\). In a restriction to blocks \(D\), a flat with full blocks \(K\) and partial occupancies \(v\) satisfies \(v(J)<F(K\cup J)-F(K)\) for every nonempty \(J\subseteq D\setminus K\). Its multiplicity is \(\prod_{i\in D\setminus K}\binom{n_i}{v_i}\), and its restriction adds \(\sum v_i\) coloops to the restriction on \(K\).

Putting \(c_i=F(\{i\})\), I expanded \(G\) exactly in the basis \(\prod_i\binom{n_i-c_i}{a_i}\). Across **2,703,420 nonzero coefficient polynomials**, each had the required weak sign at every separator for its rank, and nonnegative constant and degree-\(m\) coefficients. The \(a=0\) polynomial passed all these tests strictly. Since every size-basis weight is nonnegative and the \(a=0\) weight is one, the signs are strict for every admissible \(n\). Together with the sign at \(-\infty\), they isolate \(m\) distinct negative roots of \(G\), exhausting its degree. Each gives two distinct negative reciprocal roots of \(H^*\); in even rank the remaining root is \(-1\). No Sturm fallback was needed.

As a direct occupancy-recurrence check, take \(p=1\), \(u=(1,0,0,0)\), and \(n=(5,3,5,4,10)\). Both orientations have 610 flat occupancy types but give different ascending coefficient vectors:
\[
\begin{aligned}
d=13:\quad G&=(813490,\ 223261735,\ 3592422572,\ 7867740087,\ 1412139423),\\
d=12:\quad G&=(805522,\ 221140672,\ 3558369183,\ 7792730915,\ 1398559009).
\end{aligned}
\]
Thus changing the contraction profile changes the polynomial, but not even the separator locations need to change to certify all eight negative zeros.
