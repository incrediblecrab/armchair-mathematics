REPORT:
**The restriction hypothesis is true.** Deleting vertices \(\{1,5,12,20\}\) from the supplied colouring and retaining the order gives a 20-vertex colouring with **0 red \(\mathrm{MC}_4\)** and **0 blue \(\mathrm{AP}_7\)**. Thus \(R_{\mathrm{ord}}(\mathrm{MC}_4,\mathrm{AP}_7)\ge 21\). Together with the certified upper bound in the research log, this gives equality at 21, as conjectured—not a counterexample.

To reconstruct the colouring on \([20]\), use these hexadecimal row masks for \(i=1,\ldots,19\). For \(j>i\), edge \(ij\) is red iff bit \(j-i-1\) of row \(i\) is set, counting from the least significant bit starting at zero:
```text
7ff00 3ff80 affc 57fe 2bff 3fc0 1fe8 ff0 3f8 3e0 150 e8 54 2a 15 0 0 0 0
```

The parent colouring had 44 blue \(\mathrm{AP}_7\) copies. Exactly 182 of the 10,626 four-vertex deletions met all 44. Independently checking the displayed masks gave \(\sum_{i<j}A_{ij}(A^3)_{ij}=0\) for the strictly upper-triangular red adjacency matrix \(A\). Among all 77,520 sorted seven-sets \(a<b<c<d<e<f<g\), none had all six edges of the walk \(a,g,b,f,c,e,d\) blue.
