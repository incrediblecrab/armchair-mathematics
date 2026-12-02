REPORT:

**The downward-failure hypothesis at \((5,8)\) is ruled out.** An explicit colouring on 31 vertices avoids both a red \(\mathrm{MC}_5\) and a blue \(\mathrm{AP}_8\). Thus \(R_{\mathrm{ord}}(\mathrm{MC}_5,\mathrm{AP}_8)\ge 32\). This matches the conjectured lower bound but does not establish equality.

To rebuild the colouring, order the pairs \(1\le i<j\le31\) lexicographically by \((i,j)\). Read the following bits from left to right, with `1` red and `0` blue:
```text
000000000001111111111111110111000000001111111111111111100110001111111111111111111110000000011111111111111111110001011111111111111111111100001111111111111111111110000000000101111111111111111000000111111111111111110000010111111111111111000010111111111111111000000011111111111110000101111111111111000000111111111111000000111111111110000000111111111000010111111111000000001111110000011111111000001111111000000111110000001111000001111000011100001110001100011001000000000
```

**Exact certificate:** An independent exhaustive check found **0 of 169,911** increasing 5-tuples \(a<b<c<d<e\) with all of \(ab,bc,cd,de,ea\) red, and **0 of 7,888,725** increasing 8-tuples \(a<\cdots<h\) with all of \(ah,hb,bg,gc,cf,fd,de\) blue.

The two witnessed-edge families have maximum matching sizes **13** (forward terminal edges) and **11** (reverse outer edges). Both therefore exceed the required five in a colouring that still avoids both forbidden patterns.
