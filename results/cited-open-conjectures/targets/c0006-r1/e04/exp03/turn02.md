REPORT:
**Downward failure at \((4,9)\) is ruled out.** An explicit colouring on 27 vertices has no red \(\mathrm{MC}_4\) and no blue \(\mathrm{AP}_9\). Thus \(R_{\mathrm{ord}}(\mathrm{MC}_4,\mathrm{AP}_9)\ge 28\), matching the conjectured lower bound but not proving equality.

**Certificate.** On vertices \(1,\ldots,27\), read these 351 bits on pairs \((i,j)\), \(i<j\), in lexicographic order, with `1` red and `0` blue:
```text
000000011111111111111001100000000000001011111111111000001111111111111100110000000000001011111111110001111111111111100110000001001111111111111011111111111111001101111111111111100110000000000111111111000011001111111110001100111111111000000000111111001001101111110100110111111000000011001000000110010000111101000111101000110010011001011001000000000000000
```

The witness was found by duplicating vertices 7, 12, and 17 of the supplied 24-vertex colouring, placing each copy beside its original with a blue edge between them. Direct enumeration found **0 of 17,550** increasing quadruples red along ranks \(1,2,3,4,1\), and **0 of 4,686,825** increasing nine-tuples blue along ranks \(1,9,2,8,3,7,4,6,5\). Only the required edges were tested, in the original vertex order.
