REPORT:

**No counterexample in the 20 cases.** The shape effect is real: at both \(d=28\) and \(d=41\), replacing the half-density plane \(\{0,1,2,3\}\) by the tetrahedron \(\{0,1,2,4\}\) moves both nearest-to-zero \(\Gamma\)-roots toward zero and decreases both \(a_2-a_1\) and \(a_2/a_1\). But the ratio decreases by only about \(1.42\times10^{-5}\) and \(1.67\times10^{-5}\), respectively. Neither half-density mask minimizes the ratio: **quarter density wins at \(d=28\), eighth density at \(d=41\)**. Shape matters, but these tests give no evidence of a collision.

**Exact root brackets.** Mask \(m\) retains form value \(u\in\{0,\ldots,7\}\) iff bit \(u\) of \(m\) is set. Each table entry is \((\lfloor10^9a_1\rfloor,\lfloor10^9a_2\rfloor,\lfloor10^{12}a_2/a_1\rfloor)\); thus each integer \(n\) gives the rational bracket \([n/D,(n+1)/D)\) at its stated scale.

| Mask \(m\) | \(d=28\) | \(d=41\) |
|---|---:|---:|
| 0 | 52891396, 62556825, 1182741056803 | 52374964, 57125123, 1090695216218 |
| 1 | 53254731, 62884093, 1180817015731 | 52637189, 57362268, 1089766927854 |
| 3 | 53601068, 63241572, 1179856550876 | 52871742, 57619156, 1089791136489 |
| 7 | 53912243, 63610843, 1179896065471 | 53068977, 57878362, 1090625160801 |
| 15 (plane) | 54190613, 63987495, 1180785587219 | 53234425, 58134351, 1092044315600 |
| 23 (tetrahedron) | 54188109, 63983770, 1180771402922 | 53232992, 58131899, 1092027639969 |
| 31 | 54432533, 64356621, 1182319040891 | 53369877, 58375862, 1093797949047 |
| 63 | 54647265, 64722499, 1184368478860 | 53483770, 58605397, 1095760387389 |
| 127 | 54836383, 65078842, 1186782192490 | 53579328, 58819344, 1097799204140 |
| 255 | 55003448, 65423671, 1189446721614 | 53660203, 59017413, 1099835816959 |

**Exact certificate.** I kept \(S,T\) and the zero thin offsets fixed and computed \(H^*=K^{-1}V\) in the seven-bit quotient, with \(K_e=(-1)^e(1+\cdots+x^e)\) and \(V_e=(-x)^e\). At each dimension, the deletion, quarter, planar-half, and full \(\Gamma\) vectors matched coefficient by coefficient against separate computations using zero, two, one, and zero forms, respectively.

For **every** mask, exact integer evaluations of \(\Gamma(-z)\) alternate in sign starting positive on the following nodes, with the sign at \(+\infty\) given by the leading coefficient:

- \(d=28:\quad 0,1/16,1/13,1/9,1/7,1/5,1/4,1/3,1/2,2/3,1,2,3,5,10,+\infty.\)
- \(d=41:\quad 0,1/18,1/15,1/13,1/10,1/8,1/7,1/5,1/4,2/7,2/5,1/2,2/3,3/4,1,3/2,2,3,4,7,13,36,+\infty.\)

These give 15 and 22 disjoint sign-changing intervals, exactly the respective degrees of \(\Gamma\). Thus every \(\Gamma\)-root is simple and negative; no separator failed. Under \(H^*(x)=(1+x)^{d+3}\Gamma(x/(1+x)^2)\), this certifies **31 distinct negative zeros at \(d=28\)**, including \(-1\), and **44 distinct negative zeros at \(d=41\)**. This supports Conjecture 7.3 on the tested family, not in general.
