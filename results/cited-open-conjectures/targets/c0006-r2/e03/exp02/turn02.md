REPORT:
**Downward failure at \((4,8)\) is ruled out.** An avoiding 23-vertex prefix extends to 24 vertices. Exhaustive enumeration of the resulting colouring found **0 red \(\mathrm{MC}_4\)** among all 10,626 sorted 4-sets and **0 blue \(\mathrm{AP}_8\)** among all 735,471 sorted 8-sets. Thus \(R_{\mathrm{ord}}(\mathrm{MC}_4,\mathrm{AP}_8)\ge25\), matching the conjectured lower bound but not proving equality.

**Explicit certificate.** On vertices \(1,\ldots,24\), the hexadecimal masks below are for rows \(i=1,\ldots,23\), in order. For \(j>i\), colour \(ij\) red iff bit \(j-i-1\) of mask \(i\) is set (bit 0 is least significant); otherwise colour it blue.

```text
2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0
```

For this prefix, **\(p=1\) was the only feasible selector**. Its 92 blue \(\mathrm{AP}_6\) copies had marked starts \(\{1,2,3,8,9,10,12,13,14,15,16,17,18\}\). Removing \(1\) gives exactly the red neighbours of vertex 24. None of the prefix’s 305 red increasing two-edge paths had both endpoints in that set. The full-colouring counts above were checked directly from the masks using path order \(x_1,x_8,x_2,x_7,x_3,x_6,x_4,x_5\), independently of the SAT marks.
