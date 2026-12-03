REPORT:

**No avoiding 24-vertex prefix admits a 25th vertex.** The exact computation gives \(R_{\mathrm{ord}}(\mathrm{MC}_4,\mathrm{AP}_8)=25=\lceil(4-\tfrac12)(8-1)\rceil\). This rules out the proposed counterexample and confirms Conjecture 4.13 for \((4,8)\), not in general.

**Upper certificate.** The search covered all 24 choices of the leftmost blue neighbour \(p\) of vertex 25, plus the all-red case. No prefix edges were fixed to the known parent. Within each branch it suffices to consider an avoiding colouring with the maximum number of blue edges: for \(s>p\), the edge \(s\,25\) is then red exactly when \(s\) starts a blue \(\mathrm{AP}_6\) in the prefix.

All 25 branches were refuted. Two bounds made the exhaustive search feasible: the red neighbours of each vertex split into two blue cliques of size at most seven, so every red degree is at most 14; and six alternating edge peelings give at most \(24+23+22+21+20+19=129\) blue edges. Thus \(\sum_v(14-d_R(v))\le8\), forcing at least six red neighbours of vertex 25 to have red degree exactly 14. The search enumerated their possible neighbourhoods. Branches \(p\ge16\) closed immediately; \(p=3\) had the largest tree, with 451,239 nodes.

An independent implementation reproduced **all 25 refutation trees byte-for-byte**: 1,858,448 nodes, comprising 1,494,088 colour-propagation contradictions, 173,340 degree-bound contradictions, 190,211 neighbourhood splits and 809 edge splits. The sandbox retained the trees in `/tmp/mc4-ap8-final-certificate-p4dgiv3e/`; the `manifest.txt` SHA-256 is `f63bd885bee469435318b651959ef864436cdf5307a3af3166865f32898fe641`.

**Lower certificate.** On 24 vertices, use the following hexadecimal row masks. For \(i<j\), edge \(ij\) is red iff bit \(j-i-1\) of row \(i\) is set, least significant bit first.

```text
2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0
```

This colouring has 158 red and 118 blue edges. Direct enumeration found **0 red \(\mathrm{MC}_4\)** on all 10,626 four-sets and **0 blue \(\mathrm{AP}_8\)** on all 735,471 eight-sets, using the paper’s rank order \(1,8,2,7,3,6,4,5\).
