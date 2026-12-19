REPORT:

**No counterexample: \(\operatorname{Sp}(2m,2)\) on minus-type quadratic refinements satisfies \(\delta>89/325\) for every \(m\ge3\).** Exact counts cover \(3\le m\le17\), and a uniform lower bound covers \(m\ge7\). This rules out the proposed family, not a counterexample elsewhere.

**At \(m=17\)** the degree is \(8,589,869,056\). The full derangement proportion is \(\delta=p/q\approx0.323461484820271\), with reduced numerator, denominator, and integer margin:
```text
p = 142390620328726409649888978153000074110226348756762044597578932687977187018326677110704383763749462589109095988017931389533817687822635269753877299
q = 440208887335827765416942197548082313558038103475068782571224824285839556627961654053939257180546948998957631605644349844148646671776250593280000000
325D - 89|G| = 1439707594572921624130123490357041995274704844950936666647412829943189986518331317514389116984523311396279008828975371550485099216837000770121250214538346668797023648357464145920000
```
Here \(D=|G|\delta\) and \(|G|=2^{m^2}\prod_{i=1}^m(4^i-1)\). The smallest proportion in the exact scan was \(4321/13440\) at \(m=3\). Successive differences alternated strictly in sign, starting with \(\delta_4>\delta_3\); ranks \(8\) through \(17\) agreed to 15 decimal places.

**Counting certificate.** Take \(Q(x,y)=\sum_{i=1}^m x_i y_i+x_1+y_1\) over \(\mathbb F_2\), with polar form \(B\), and \(H=O(Q)\). The minus refinements are \(Q+B(v,-)\) with \(Q(v)=0\). Thus \(h\in H\) fixes exactly \(z(T)\) minus refinements, where \(T=\ker(h-I)\) and \(z(T)\) counts its \(Q\)-zeros including \(0\). Weighting each fixed pair by the reciprocal of its number of fixed forms counts each nonderangement once. Hence
\[
\delta=1-\sum_T \frac{p_T}{z(T)},\qquad
\sum_T N(S,T)p_T=\frac1{|O(S)|},
\]
where \(p_T\) is the stabilizer probability of fixed-space type \(T\), and \(N(S,T)\) counts subspaces of type \(S\) in \(T\). The second identity counts pointwise-fixed copies of \(S\) by Witt extension. Its diagonal is one, so descending dimension gives the exact probabilities.

At \(m=3\), direct enumeration of all **25 stabilizer conjugacy classes** matched the inversion type by type. The resulting pairs (fixed minus forms, number of stabilizer elements) were
\[
(1,23744),(2,16740),(3,5184),(4,4005),(6,1620),
(8,270),(10,240),(16,36),(28,1).
\]
They give \(D=466668\) out of \(1451520\), with integer margin \(22481820\).

**Why larger ranks cannot reverse the result.** For \(m\ge7\) and each quadratic type \(S\) of dimension \(d\le3\), the fixed-space probability satisfies \(p_S\ge1189/(5670|O(S)|)\). To see this, condition on \(\dim T\equiv d\pmod2\), an event of probability \(1/2\) by the Dickson invariant. For a copy \(A\) of \(S\) in \(T\), its codimension \(c\) in \(T\) is then even, so
\[
\mathbf1_{c=0}\ \ge\ \prod_{j=1}^3\frac{4^j-2^c}{4^j-1}.
\]
In the Gaussian-binomial basis \({c\brack k}_2\), the coefficients are \(1,-157/405,22/135,-8/135\). Summing \({c\brack k}_2\) over copies \(A\) counts flags \(A\le U\le T\) with \(\dim U=d+k\). Their conditional expectation is \(2^{k(k+1)/2}/(|O(S)|\,|\mathrm{GL}_k(2)|)\): every quadratic type of dimension at most six embeds, and its pointwise stabilizer meets both parities via a transvection along a nonsingular vector in \(U^\perp\). Substitution gives the stated \(p_S\) bound.

The sums of \((1-1/z(S))/|O(S)|\) in dimensions \(0,1,2,3\) are respectively \(0,1/2,17/24,55/192\). All omitted contributions are nonnegative, giving the uniform certificate
\[
\delta\ \ge\ \frac{1189}{5670}\frac{287}{192}
=\frac{48749}{155520}
=\frac{89}{325}+\frac{400429}{10108800}
\qquad(m\ge7).
\]
