REPORT:

**I excluded every twelve-input Boolean gate of degree at most five whose diagonal slope satisfies \(|h'(p)|>\sqrt5\) at an interior fixed point.** The exact enumeration left eight layer profiles; all eight are unrealizable. This does **not** exclude a gain from opposing coordinate derivatives. I found no Boolean realization with \(\sum_i|\partial_i h|>\sqrt5\), and no Lean proof of `answer_P` or `answer_notP`.

**Diagonal exclusion.** Write \(g\) for the \(0/1\) output and \(N_k\) for its number of ones on layer \(k\). Then \(N_k/\binom{12}{k}\) is polynomial in \(k\) of degree at most five: a monomial of degree \(j\) averages to \(\binom{k}{j}/\binom{12}{j}\) on that layer. Interpolating from layers \(0,1,2,10,11,12\) and enforcing integral counts between zero and layer capacity gave 246,814 profiles. For each, the calculation formed
\[
h(p)=\sum_k N_k p^k(1-p)^{12-k}.
\]
Exact Bernstein subdivision discarded intervals where \(h-p\) had no interior zero or where \(|h'|\le\sqrt5\), checking subdivision seams separately. Only eight profiles remained. They are accounted for as follows.

1. Two profiles have \(h(p)-p=p^2(p-1)(ap^2-bp+11)\), with \((a,b)=(43,46),(41,45)\). Two more are their simultaneous input/output complements. These are genuine *polynomial* gains: at the smaller quadratic root \(r\), the slope is \(1+r^2(1-r)\sqrt{b^2-44a}>56/25>\sqrt5\). For the first case use \(9/25<r<1/2\) and \(\sqrt{224}>374/25\); for the second use \(11/30<r<1/2\) and \(\sqrt{221}>74/5\).
2. Two profiles satisfy \(N_{12-k}=\binom{12}{k}-N_k\), with first seven counts respectively
   \[
   (0,3,9,1,9,162,462),\qquad (0,4,13,4,1,148,462).
   \]
   The last two profiles are their output complements. To check membership in the enumeration, for \(s=3,4\) the displayed profiles have
   \[
   1-2h((1-z)/2)=\tfrac94z-(2+s/2)z^3+(s/2+3/4)z^5.
   \]
   Thus \(1/2\) is fixed and the slope there is \(9/4\), or \(-9/4\) after output complementation.

Here are realization obstructions for both groups, independent of the logged sharp quintic bound.

For the first group, both original profiles have \(N_1=1,N_2=0,N_{12}=1\); their \((N_{10},N_{11})\) are respectively \((23,3),(29,4)\). Fix the unique accepting singleton's coordinate to one, and call the resulting eleven-bit layer counts \(b_t\). The symmetric part of its layer density,
\[
U_t=\frac{b_t+b_{11-t}}{2\binom{11}{t}},
\]
is polynomial of degree at most two in \(t(11-t)\): it has degree at most five in \(t\) and is invariant under \(t\mapsto11-t\). Now \(U_0=1\), \(U_1\le N_{11}/22\) since \(b_1=0\), and \(U_2\ge(N_{10}-11)/110\) since at most eleven ten-sets omit the fixed coordinate. Interpolation at \(t(11-t)=0,10,18\), evaluated at \(30\), gives
\[
U_5=\tfrac43U_0-\tfrac92U_1+\tfrac{25}6U_2.
\]
The lower bounds are \(155/132\) and \(158/132\), respectively. Both contradict \(U_5\le1\). Complementing inputs and output preserves realizability, so this eliminates all four.

For the second group, form a thirteen-bit gate \(G(x,0)=g(x)\), \(G(x,1)=1-g(1-x)\). Its sign representation is odd and still has degree at most five: the lift sends a sign monomial of degree \(j\) to one of degree \(j\) for odd \(j\), or \(j+1\) for even \(j\). By the displayed layer symmetry the number of accepting four-sets is \(N_4+N_3\), respectively **10 or 5**.

For any coordinate pair, let \(R\) count accepting four-sets containing exactly one member of the pair. Average the sign output over settings \(01,10\) on this pair. The resulting eleven-bit function is odd of degree at most five, with dyadic Fourier coefficients. Its sum on layer three equals \(\binom{11}{3}-R\). On that layer the sum of an individual character of size \(1,3,5\) is respectively \(75,-5,-5\), by counting the intersection with its support. Hence the integer \(\binom{11}{3}-R\) is five times a dyadic rational, so \(5\mid R\).

In the incidence matrix whose rows are the accepting four-sets, every two columns therefore have distance divisible by five. With five rows all columns agree up to complementation. With ten rows there are at most two column classes up to complementation: three distinct classes would have representatives at pairwise distance five, whereas the sum of the three pairwise Hamming distances is even. The matrix thus has at most two distinct rows in the first case and four in the second, contradicting the required five or ten distinct four-sets. This also eliminates the output complements.

**Absolute-derivative screen.** For block sizes \((5,5,1,1),(5,4,2,1),(5,3,3,1),(4,4,3,1)\), exact enumeration gave respectively \(72,144,632,512\) fully relevant block-symmetric tables of degree at most five. The enumeration used the product basis \(\prod_j\binom{|x_j|}{a_j}\), imposing zero coefficients above total degree five. I included arbitrary individual input reflections, not just whole-block reflections: within a block it suffices to specify the number reflected, but the derivatives of reflected and unreflected bits were **kept separate**. Among 36,320 orbit-representative/reflection/output tests, 2,208 had no interior root by the initial sign test, 2,088 had at most five active derivatives, and 32,024 were excluded by exact Bernstein bounds on the sum of absolute derivatives. At a fixed point the active-derivative shortcut follows from Bessel: the standardized output has norm one and its coefficients against the standardized input bits are precisely the individual derivatives. The partitions \((5,5,2),(5,4,3),(4,4,4),(4,4,2,2)\) had no fully relevant table.

For unrestricted gates, the two-sign-class relaxation also narrowed the remaining biases. It averages a hypothetical gate within its two derivative-sign classes, retaining the fixed-point equation and the **signed class difference**, which for the correct classes equals the absolute sum. The inequalities came from layer capacities and fair restrictions; interval bounds used dyadic LP multipliers checked by integer arithmetic, charging the full coefficient residual using \(|\widehat g(S)|\le1\).

In particular, **if the research log's fair bound \( |\mathbb Ef|+\sum_i|\widehat f(\{i\})|\le17/8\) is used**, only the following regions remain. Normalize \(p\le1/2\) by simultaneous input/output complementation and put \(z=1-2p\).

| Number of bits assigned negative derivative sign | Remaining \(256z\) |
|---:|---|
| 1 | \([80,93]\) |
| 3 | \((23,37]\) |
| 4 | \((23,64]\) |

Two details close the ends of the interval. Near fair bias, independently fix each bit to zero with probability \(z\), leaving the others fair. The expected signed sum of free-bit derivatives is \((1-z)L\) for the optimizing signs, and the expected sign-output mean is \(z\) at a fixed point. The logged bound gives \(z+(1-z)L\le17/8\); for \(256z\le23\) this gives \(L\le521/233<\sqrt5\). At the other end, no logged bound is needed: for \(0<p\le1/128\), fixedness forces \(g(0)=0\) and \(N_1\le1\), since \((1-p)^{12}>p\) and \(2p(1-p)^{11}>p\). Except for at most one bit, the derivative difference vanishes when all other bits are zero, so its magnitude is at most \(11p\). Thus \(L\le1+132/128<\sqrt5\).

The attempted joint cofactor-incidence screen timed out and supplied **no** exclusion for the remaining mixed-sign regions. The diagonal route is exhausted at this arity; the mixed-sign route remains open.
