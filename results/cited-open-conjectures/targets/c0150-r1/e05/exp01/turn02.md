REPORT:
No two distinct rooted trees of orders 1–19 have the same leaf-extension ratio \(S_{A^+}/S_A\). The search pooled all 7,421,146 rooted isomorphism types, comparing 27,536,700,266,085 unordered pairs, including pairs of different orders.

I computed \(S_A=L(B_A)\) and \(S_{A^+}=L(((1-q)^{-1}-z)B_A)\), where \(B_A(z)=z\prod_U(S_U-B_U(z))\) over the root’s child branches and \(L(z^j)=(1-q^j)^{-1}\). Modulo \(p=998244353\), no ratio denominator vanished at either evaluation point.

At \(q=3\), the pooled ratios gave 7,366,196 singleton buckets, 27,355 doubletons, and 80 triples. Of the 27,595 tied pairs, 14,884 were cross-order. **Every tie separated at \(q=243\)**: over precisely those pairs, the product of \((S_{A^+}S_B-S_AS_{B^+})^2\) evaluated to \(137314636\not\equiv0\pmod p\). This certifies inequality of the rational functions; no pair survived to require an exact numerator comparison.

The proposed leaf move therefore cannot produce a counterexample when both rooted pieces have at most 19 vertices. This supports Conjecture 2.11 in the tested family, but is not an exhaustive check of all trees through order 39 or a proof of the conjecture.
