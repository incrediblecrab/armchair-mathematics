REPORT:

**No counterexample.** All 995 residual triples had \(D=[x^d](P_{m-1}P_{n+1}-P_mP_n)>0\): 50 triples with \(14\le n\le17\), and 945 with \(18\le m=n\le44\). The smallest difference was exactly \(33067337205366628461\), at \((m,n,d)=(14,14,13)\).

The insertion drain \(J_d-J_{d-1}\) was positive in only 113 triples, all on the latter diagonals. Its largest ratio to \((n-m+1)S_d\) occurred uniquely at \((44,44,14)\) and was exactly

```text
1142930366022112075287445931964743844942285626711429487771109566446411278985342707629236663240714089863
/
5065702553088083548935340018789863138097028882609685215679061696538942705592902510683521245825412547141
```

Thus even the largest drain consumed **less than 22.6%** of the coefficient it would need to exceed. On the diagonals \(18\le n\le44\), the maximum ratio increased strictly with \(n\); its degree was 13 through \(n=39\) and 14 thereafter.

Rows through 45 were computed by RSK hook-length sums. Every cumulative-difference insertion count \(B_t(k)\) agreed with the independent first-row branching sum, and every reported \(D\) agreed with direct convolution of the two original products. This rules out the proposed mechanism in the tested range. **Together with the separate certificates in the research log, it closes all \(n\le300\)**; it favors Conjecture 1.3 but does not prove it for larger \(n\).
