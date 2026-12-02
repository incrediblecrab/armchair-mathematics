REPORT:
**Downward failure at \((6,6)\) is ruled out.** Both SAT instances found the same 27-vertex colouring. Exhaustive enumeration of all \(\binom{27}{6}=296{,}010\) increasing six-tuples found **0 red \(\mathrm{MC}_6\)** and **0 blue \(\mathrm{AP}_6\)**. Thus \(R_{\mathrm{ord}}(\mathrm{MC}_6,\mathrm{AP}_6)\ge 28\), matching the conjectured value from below. This is not a counterexample and does not establish the upper bound.

To rebuild the colouring, take vertices \(1,\ldots,27\) and read the following bits on pairs \((i,j)\), \(i<j\), in lexicographic order, with `1` red and `0` blue. For each \(a<b<c<d<e<f\), the red traversal checked was \(a,b,c,d,e,f,a\); the blue traversal was \(a,f,b,e,c,d\).

```text
000011111111111110111100010000000011111111111111111001111111111111111110101000011111111111111111111111111111111111110101001000111111111111111000101111111111111111010111101111011111000000011110111111000111111111111110000111111111111011111111111111001111111111110000111111111000111111111000011111110001111111001111111000011110001111001010010101010000000
```

Both witness patterns occur for the **same** red cycle \(Q=(1,6,9,17,21)\). The red cycle \((2,11,16,22,24)\) misses \(Q\). Red cycles meeting \(Q\) only at \(1,6,9,17,21\), respectively, are \((1,7,11,16,22)\), \((3,6,13,16,22)\), \((3,8,9,18,22)\), \((2,11,17,22,24)\), and \((2,11,16,21,24)\). Every selected cycle passed the bracketing check for every outside vertex, including the wraparound gap.
