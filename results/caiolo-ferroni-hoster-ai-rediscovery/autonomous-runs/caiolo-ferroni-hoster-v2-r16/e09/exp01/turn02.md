REPORT:

No counterexample. The inequality \(W_1W_3>A\,W_{13}\) holds for **every parameter choice in all three tested families**, not just on the sampled grid. Their dual Chow polynomials have four distinct negative real zeros. This supports the proposed inequality as a route to Conjecture 7.3 in rank five, but does not establish it for every geometric lattice.

Let \(P=T_3(U_{2,a}\oplus U_{2,b})\) and \(Q=T_4(P\oplus U_{2,c})\). The exact bounds below hold for all line sizes \(a,b,c,d\ge2\) and all prime powers \(q\).

| Rank-five matroid | Lower bound on \(\dfrac{W_1/A}{W_{13}/W_3}\) | Lower bound on \(\dfrac{B^2}{4AC}\) |
|---|---:|---:|
| \(T_5(Q\oplus U_{2,d})\) | \(4/3\) | \(75/13\) |
| \(T_5(Q\oplus \mathrm{PG}(3,q))\) | \(6/5\) | \(21/4\) |
| \(T_5(Q\oplus U_{2,d}\oplus \mathrm{PG}(3,q))\) | \(6/5\) | \(21/4\) |

**Exact certificate.** Let \(f_S\) count ordinary flat chains with internal ranks \(S\). Expanding the interval Möbius numbers gives \(W_I=\sum_{S\supseteq I}(-1)^{|S|}f_S\) in rank five. On all 16 flag-count coefficients, the defining incidence inversion agreed with
\[
H^*(x)=A(1+x)^4+Bx(1+x)^2+Cx^2,\qquad
B=W_1+W_2+W_3-3A,\quad C=W_{13}-W_1-W_3+A.
\]
To compute \(f_S\) for a truncated sum, I summed over weakly increasing pairs of coordinate ranks adding to each rank in \(S\), multiplying the two projected flag counts after removing endpoints and repeats. For the projective factor these counts are products of Gaussian binomials. After shifting each size parameter and \(q\) by 2, every table bound held **coefficientwise** after clearing its denominator. In particular, \(W_1W_3-AW_{13}\) had respectively 81, 314 and 827 nonzero coefficients, all positive. Since \(B^2>4AC\) and the gamma coefficients are positive, both gamma roots are negative; each gives two distinct negative reciprocal zeros of \(H^*\).

For a numerical check, the first family at \(a=b=c=d=2\) gives \((A,W_1,W_2,W_3,W_{13})=(28,126,215,170,508)\). Thus \(W_1/A=9/2>254/85=W_{13}/W_3\), and the defining inversion gives \(H^*(x)=28+539x+1262x^2+539x^3+28x^4\), with gamma discriminant \(155449\). Increasing all four line sizes together makes the flag ratio tend to \(4/3\): the first bound is sharp, but stays strictly above the failure threshold \(1\).
