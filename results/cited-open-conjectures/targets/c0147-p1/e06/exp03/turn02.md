REPORT:
No counterexample was found. Across all **38 normalized Schur coefficients** in the proposed ranges, exact expansion gave **50,669 positive coefficients, 21,308 zeros, and no negatives**. Every polynomial had interval support, had coefficient \(1\) at both endpoints, and was weakly increasing to the reciprocity midpoint.

| Target | Tested range | First nonzero degree \(L\) | Reciprocity exponent \(D\) |
|---|---:|---:|---:|
| Rectangle \((3^{2k})\) | \(3\le k\le12\) | \(3(k-1)^2+1\) | \(18k^2-14k+7\) |
| Perturbation \((3^{2k-1},2,1)\) | \(3\le k\le12\) | \(3(k-1)^2\) | \(18k^2-14k+7\) |
| Extended rectangle \((3^{2h})\), \(k=h+1\) | \(3\le h\le20\) | \(3h^2-5h+3\) | \(18h^2-5h+8\) |

The support was exactly \([L,D-L]\) in each tested case. **Moving one box advanced the first nonzero term by one degree without making it negative.** For example, at \(k=3\), \(\mu=(8,7,3)\), the rectangle starts \(q^{13}(1+18q+168q^2+1082q^3+\cdots)\), while the perturbation starts \(q^{12}(1+20q+207q^2+1473q^3+\cdots)\).

I computed the three-variable dual Jacobi–Trudi determinant on \((1+\cdots+q^{k-1})Y\), extracted \([P_\mu]\) by descending monic elimination using the horizontal-strip weights, and multiplied by \(\prod_{c\in\mu}[\operatorname{arm}(c)+1+k\operatorname{leg}(c)]_q\). The rectangular top monomial had the predicted coefficient \(q^{3k(k-1)}\) in all ten paired tests. The results rule out the proposed counterexamples throughout the tested ranges and favor Haglund’s conjecture, but do not prove it.
