REPORT:
**No counterexample at \(k=3\).** Across 35 tested \((\mu,\lambda)\) pairs, the normalized Schur coefficients had **31,872 positive scalar coefficients, 2,836 zeros, and none negative**. Every polynomial was reciprocal and unimodal, and every zero lay outside its occupied degree interval.

| Dominance interval | Cases | Positive | Zero | Negative |
|---|---:|---:|---:|---:|
| Four-shape seed | 1 | 129 | 32 | 0 |
| Nine-shape family, \(2\le u\le16\) | 15 | 15,253 | 1,472 | 0 |
| Nine-shape family, \(4\le h\le22\) | 19 | 16,490 | 1,332 | 0 |

I computed the monomial coefficients of \(S=s_\lambda[Y+qY+q^2Y]\) by grouping tableau letters in triples. Descending monomial subtraction using Macdonald branching gave \(b=[P_\mu]S\). By (2.1) and the Macdonald norm formula, the target is \(F_3=b\prod_{c\in\mu}[\operatorname{arm}(c)+1+3\operatorname{leg}(c)]_q\).

For the four-shape seed, the predicted \([m_{(10,7,4)}]S=q^{18}(1+q+q^2)^3\) held exactly. The resulting \(F_3\) is positive precisely in degrees \(16\) through \(144\), with \([q^{16}]F_3=2\) and \([q^{80}]F_3=1{,}656{,}977{,}785{,}911{,}956\). The first nine-shape seeds gave \([q^{53}]F_3=326{,}476{,}586{,}070\) at \(u=2\) and \([q^{63}]F_3=47{,}246{,}758{,}274{,}391\) at \(h=4\).

These intervals look unpromising as a source of counterexamples. The scans cover every degree for the stated parameters, but do not settle either infinite family or the general conjecture.
