REPORT:

**The action of \(G=\Omega_{10}^-(2)\) on \(G/U_5(2)\) is not a counterexample.** Its exact derangement proportion is
\[
\delta=\frac{14\,183\,783\,437\,824}{25\,015\,379\,558\,400}
      =\frac{493519}{870400}.
\]
The integer comparison is \(325D-89|G|=2\,383\,360\,836\,595\,200>0\). This rules out the tested action, not a counterexample to Question 2.24 elsewhere.

Take \(V=\mathbb F_4^5\) with \(Q(v)=\sum_i v_i^3\), viewed over \(\mathbb F_2\). The stabilizer \(H=N_G(\mathbb F_4^\times)=U_5(2)\) has order \(41\,057\,280\), giving a faithful transitive action of degree \(609\,280\). A coset is fixed exactly when the element is conjugate into \(H\). Coordinatewise squaring normalizes \(H\) and lies in \(O=O_{10}^-(2)\setminus G\), so even when an \(O\)-class splits in \(G\), either both halves meet \(H\) or neither does.

Restricting the **141 unitary classes** to \(\mathbb F_2\) hit **48 of the 93 full-orthogonal classes contained in \(G\)**. The missed mass breaks down as follows:

| Missed elements | \(O\)-classes | Element count | Proportion of \(G\) |
|---|---:|---:|---:|
| Order divisible by 7 | 4 | 3,573,625,651,200 | \(1/7\) |
| Order divisible by 17 | 2 | 2,942,985,830,400 | \(2/17\) |
| All other missed classes | 39 | 7,667,171,956,224 | \(109849/358400\) |

The two absent primes force only \(31/119<89/325\). The additional missed classes contribute **more mass than the two absent primes combined**.

**Certificate for the 39 additional classes.** In the table, \(b\) is the dimension of the generalized \(1\)-eigenspace, signed by its orthogonal type. The notation \(r[\lambda]\) gives the Jordan block lengths at each root in the Frobenius/inversion orbit of order \(r\); for \(r=3,5,9\) that orbit is unique. An entry \(P:c\) gives the nonsingleton Jordan block lengths on the \(1\)-primary space and the **full** centralizer order \(c=|C_O(g)|\). A dash means no such blocks; \(\times2\) denotes two distinct classes with the stated data. Each listed class contributes \(2|G|/c\) elements.

| \(b\) | Other primary factors | Missed classes \(P:c\) |
|---:|---|---|
| \(-10\) | none | \(22:743178240;\ 24:184320;\ 33:983040;\ 2222:2359296;\ 26:1536\;(\times2);\ 44:12288;\ 44:4096;\ 2224:12288;\ 2233:49152;\ 28:128\;(\times2);\ 46:256\) |
| \(-6\) | \(3[1,1]\) | \(22:3456;\ 24:288\) |
| \(-6\) | \(3[2]\) | \(22:1152;\ 24:96\) |
| \(-4\) | \(3[1],5[1]\) | \(-:1800;\ 22:120\) |
| \(-2\) | \(5[2]\) | \(-:120\) |
| \(0\) | \(3[1],5[2]\) | \(-:60\) |
| \(2\) | \(3[1,1],5[1]\) | \(-:180\) |
| \(2\) | \(3[2],5[1]\) | \(-:60\) |
| \(4\) | \(3[1,1,1]\) | \(22:5184\) |
| \(4\) | \(3[1,2]\) | \(22:576\) |
| \(4\) | \(3[3]\) | \(22:96\) |
| \(4\) | \(9[1]\) | \(22:72\) |
| \(6\) | \(5[1]\) | \(-:201600;\ 22:1920;\ 22:960;\ 24:80;\ 33:160\) |
| \(8\) | \(3[1]\) | \(22:276480;\ 24:1152;\ 33:3072;\ 2222:18432;\ 26:192\;(\times2);\ 44:384\) |

The fusion test used more than Jordan block lengths: on the \(1\)-primary space it distinguished the orbits of invariant nonsingular quadratic forms under the Jordan matrix’s linear centralizer, testing which admit a commuting fixed-point-free scalar of order three. On the other primary spaces, restriction of scalars takes each block at \(z\) to blocks at \(z\) and \(z^2\). The resulting class sizes sum to \(|G|\), and weighting each size by its computed number of fixed cosets also gives \(|G|\).
