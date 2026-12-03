REPORT:
**The downward hypothesis is false.** An unrestricted SAT search found a colouring of \(K_{33}^{<}\) with **zero red \(\mathrm{MC}_9\)** and **zero blue \(\mathrm{AP}_5\)**. Thus \(R_{\mathrm{ord}}(\mathrm{MC}_9,\mathrm{AP}_5)\ge 34\). This matches the conjectured lower bound; it neither proves equality nor gives a counterexample to Conjecture 4.13.

**Colouring.** On vertices \(1,\ldots,33\), start with \(ij\) blue exactly when \(1\le j-i\le3\). Recolour \((3,5),(3,6),(30,33)\) red and \((1,33),(2,6),(3,33)\) blue.

**Exact certificate.** Let \(A_{ij}=1\) if \(i<j\) and \(ij\) is red, and \(0\) otherwise. Integer matrix multiplication gave \(\sum_{i,j}(A^8)_{ij}=16\) but \(\sum_{i,j}A_{ij}(A^8)_{ij}=0\): all 16 red increasing paths on nine vertices have blue closing edges. Independently, enumeration of all \(237{,}336\) tuples \(a<b<c<d<e\) found none with \(ae,be,bd,cd\) all blue, exactly the condition for the ordered path \(a,e,b,d,c\).
