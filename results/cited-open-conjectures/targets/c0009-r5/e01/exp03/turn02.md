REPORT:

The 27-vertex SAT instance has a verified coloring, so \(R_{\mathrm{ref}}(P_9^{\mathrm{alt}},C_4^{\mathrm{mon}})\ge 28\). **The hypothesis \(R=27\) is ruled out.** This matches the conjectured lower bound but does not prove equality.

To reconstruct the coloring, list the pairs \(0\le i<j\le26\) in lexicographic \((i,j)\) order. Assign one bit per pair, with `1` blue and `0` red:

```text
000000000001111111111111110000011111111111110000101000000000111111111111111000111111111111100101010000000111111111111101011111111111110010101111111111111100101010000000111111111111000000110111111111000000010111111110000000111111111000100111111111000000011111110000001111111000001111111000011010100001101010001101010011010101101010000000000000000000000
```

**Exact certificate:** The coloring has 199 blue edges. Across all \(\binom{27}{9}=4{,}686{,}825\) sorted 9-subsets, the red path count was **0** for rank order \(p=(0,8,1,7,2,6,3,5,4)\) and **0** for its reflection \(8-p\). For the strictly upper-triangular blue adjacency matrix \(U\), the blue monotone 4-cycle count was \(\sum_{i<j}U_{ij}(U^3)_{ij}=\mathbf{0}\). These checks used only the edge colors, not the SAT ranks.

The searches restricted to shifts of 7 or 8 returned UNSAT; the search restricted to host-reflection symmetry produced the witness.
