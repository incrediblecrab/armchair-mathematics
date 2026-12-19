REPORT:
**The downward hypothesis is false.** There is a colouring on 32 vertices with disjoint red \(\mathrm{MC}_6\) and \(\mathrm{MC}_5\), but no red \(\mathrm{MC}_7\) and no blue \(\mathrm{AP}_6\). Thus \(R_{\mathrm{ord}}(\mathrm{MC}_7,\mathrm{AP}_6)\ge 33\), consistent with the conjecture. This does not prove equality.

**Explicit colouring.** List the pairs \((i,j)\), \(1\le i<j\le32\), in lexicographic order, starting at bit 0 (least significant). Colour a pair red if its bit is 1 and blue otherwise:
```text
2a9c78a0f8fe1f83fc3fe1ff87ff0fff0fff87ffe1fffc3fffc3fffe1ffff87ffff8ffffe0fffff87ffffe0bfffffd7fffffbfffffa0bfffffc7fffff40
```

**Exact certificate.** The mask has 379 red edges and 117 blue edges. Its disjoint red cycles have vertex lists \((1,8,14,19,24,30)\) and \((2,6,11,16,21)\), each closed from last to first. Exhaustive enumeration of all \(3{,}365{,}856\) increasing 7-tuples found **0** with six red consecutive edges and a red closing edge. Of all \(906{,}192\) increasing 6-tuples \(a<b<c<d<e<f\), **0** had all five edges of \(a,f,b,e,c,d\) blue.

All 462 relative anchor orders survived the 11-vertex screen. Three of the 56 tested extensions of the 27-vertex seed avoided both targets at 32; the mask above is one of them.
