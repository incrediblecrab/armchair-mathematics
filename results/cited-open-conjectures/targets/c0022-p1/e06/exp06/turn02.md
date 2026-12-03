REPORT:

**Both quotients fail the distance-regularity test.** Neither gives a counterexample to the endpoint conjecture.

| Parameter space \(B\) | Rank-seven codewords \(A_7\) | Mean rank-four representatives per distance-three coset |
|---|---:|---:|
| \(\mathrm{GF}(512)\) | 43,435 | \(39424/1860423\) |
| \(\mathrm{GF}(4^9)\) | 7,427,385 | \(118272/32639\) |

For a reproducible count, take \(F=\mathbb F_2[g]\) with primitive modulus \(g^{18}+g^5+g^2+g+1=0\). For \(x\ne0\), the kernel equation is \(a=bx^3+b^{128}x^{65535}\). Enumerating one \(x\) per \(\mathrm{GF}(4)\)-line, rank seven occurs when exactly five lines give the same \(a\in\mathrm{GF}(512)\). For \(b=1,g,g^2\), respectively, the numbers of such \(a\) were **85, 0, 0**; no kernel had more than five lines. Congruence by multiplication by \(t\ne0\) sends \(b\) to \(t^{516}b\), so these representatives cover the three cube classes. All 511 nonzero subfield elements are cubes, while the full field has 87,381 nonzero cubes. Thus the two counts are \(85\cdot511\) and \(85\cdot87381\).

The noninteger means are decisive. Minimum code rank seven gives each distance-three coset a unique rank-three representative. There are \(K_3=27{,}797{,}770{,}713{,}720\) such representatives, and each rank-seven word has \(|U(7,2)|/(|U(3,2)||U(4,2)|)=13{,}561{,}856\) ordered rank-\((3,4)\) decompositions. Double counting gives the means above. In a distance-regular quotient, the number of four-step walks from zero must be constant on shell three. Each walk lifts uniquely; the rank-three representative contributes a fixed number of walks, and each additional rank-four representative contributes another fixed positive number. Hence the number of rank-four representatives would have to be constant, with an **integer** mean. Both candidates fail before any distortion-score comparison.
