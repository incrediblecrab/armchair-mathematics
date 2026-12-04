REPORT:

**No counterexample exists in this family.** All \(\binom{275}{10}=577{,}650{,}032{,}228{,}879{,}610\) labelled nonnegative capacity vectors of total length 265 are excluded, for every \(A\in M_5(\mathbb F_3)\). This includes every logged profile that instantiates at length 265. It does not settle Conjecture 1.1 outside this family.

Split each of the eleven capacities, **including the zero capacity**, into packets of 27 and a remainder. Let \(m\) be the total number of packets, \(z\) the zero remainder, and \(a_i,b_i\) the two remainders at site \(i\). Each packet sums to zero. Three terms from each side of site \(i\) also sum to zero, since \(3e_i+3(-e_i+9A_i)=27A_i=0\). Thus a 135-term zero sum exists whenever
\[
135=27j+6u+t,\qquad
0\le j\le m,\quad 0\le u\le\sum_i\left\lfloor\frac{\min(a_i,b_i)}3\right\rfloor,\quad 0\le t\le z.
\]
Exact coefficient enumeration over the five remainder pairs found **835,352,566,048** capacity vectors missing this test. **Every miss had \(m=4\).**

Those misses have a uniform infeasibility certificate. Reserve the four packets. The remaining sequence \(R\) has length \(157=D(C_{27}^5)+27-1\), so the paper’s Lemma 2.1 gives
\[
1+\sum_{j=1}^{5}(-1)^jN_{27j}(R)\equiv0\pmod3.
\]
At least one \(N_{27j}(R)\) is positive. Adjoin \(5-j\) reserved packets to that subsequence: the result has exactly 135 terms and sum zero. This rules out every avoiding matrix without enumerating matrices individually.

As a direct check of the forbidden-output formulation, for positive capacities \((125,26,26,26,26)\), perturbed capacities \((2,2,2,2,26)\), and two zeros, the exact bitset convolution marked **58,993 of 59,049** pairs \((\rho,h)\) forbidden. At **192** inputs, including \(\rho=(2,0,0,0,0)\), all 243 outputs were forbidden.
