REPORT: The 29-vertex forcing hypothesis is false. Branch 3 yielded a colouring of \(K_{29}^{<}\) with no red \(\mathrm{MC}_8\) and no blue \(\mathrm{AP}_5\). This proves \(R_{\mathrm{ord}}(\mathrm{MC}_8,\mathrm{AP}_5)\ge 30\). Together with the previously certified upper bound of 30, it gives equality, matching Conjecture 4.13 at \((8,5)\) rather than refuting it.

To rebuild the colouring, list the pairs \(1\le i<j\le29\) in lexicographic order, starting at bit 0 (the least significant bit). Colour a pair red if its bit in this hexadecimal integer is 1, blue otherwise:

`24e71f3e3f7fc7f4ffafd07ff9ffebff83fff7fff87fff5ffff0ffff87ffff5ffffdbffffa2ffffff7ffffe6ffffe0b7fff78`

The mask has **325 red edges and 81 blue edges**. An independent enumeration found **0 of 4,292,145** increasing 8-tuples with all seven consecutive edges and the closing edge red, and **0 of 118,755** increasing 5-tuples \(a<b<c<d<e\) with all four edges \(ae,eb,bd,dc\) blue. On the branching cycle, \((1,5)\) and \((5,9)\) are red; \((9,13)\) is its first blue edge.
