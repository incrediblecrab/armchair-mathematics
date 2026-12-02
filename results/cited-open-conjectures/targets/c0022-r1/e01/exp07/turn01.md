REPORT:

**Neither family yields a counterexample.** For every \(m\ge2\), both have diameter \(d=\lfloor m/2\rfloor\), and the score in (2) is uniquely maximized at \(i=d\).

I computed the cosines by averaging \(P_i=A_i/k_i\) over distance layer \(i\). In both graphs this amounts to choosing a representative differing from the base vertex in \(2i\) coordinates: each class in the layer has one such representative, or exactly two when \(2i=m\). Thus folding does not change the normalized average, even at the last layer.

**Folded Johnson graph.** For membership bits \(x_a\), take the complement-invariant second-level function \(f=(x_1-x_2)(x_3-x_4)\). At a base subset containing \(1,3\) but not \(2,4\), remove \(i\) elements and independently add \(i\) outside elements. Expanding the product gives
\[
u_i=\frac{(m-i)(m-i-1)+i(i-1)}{m(m-1)}-\frac{2i(m-i)}{m^2}
=1-\frac{2(2m-1)i(m-i)}{m^2(m-1)}.
\]
Swapping coordinates within either marked pair shows \(P_i f=u_i f\) also at vertices where \(f=-1\) or \(0\).

**Halved folded cube.** The character \(\chi(x)=(-1)^{x_1+x_2}\) descends modulo complement. It changes sign exactly when the \(2i\) flipped coordinates include one of the two marked positions. Hence \(P_i\chi=u_i\chi\), with
\[
u_i=1-4\frac{\binom{2m-2}{2i-1}}{\binom{2m}{2i}}
=1-\frac{8i(m-i)}{m(2m-1)}.
\]

Both computed sequences are for \(\theta_1\): each is strictly decreasing, as is the \(\theta_1\) sequence by Lemma 2.1. Distinct nonconstant cosine sequences are orthogonal with layer weights \(k_i\) by (6), whereas two strictly decreasing sequences of weighted mean zero have positive weighted inner product.

Normalizing at \(i=1\) therefore gives the same exact certificate in both families:
\[
S_i=\frac{i(m-i)}{m-1},\qquad R_i=\frac{i^2}{S_i}=\frac{i(m-1)}{m-i},\qquad
R_{i+1}-R_i=\frac{m(m-1)}{(m-i-1)(m-i)}>0\quad(1\le i<d).
\]
Thus \(c_2^2=R_d=d(m-1)/(m-d)\). This proves the diameter endpoint wins throughout these two families; it does not settle the general conjecture.
