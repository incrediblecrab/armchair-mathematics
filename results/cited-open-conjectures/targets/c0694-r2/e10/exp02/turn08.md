REPORT:

**No counterexample was found. The \(h\)-invariant hypothesis remains open.** The best verified packing used 2,990 length-four center orbits. Their 4,664,400 actual transposition products were all distinct: they covered 15,391 of the 16,800 length-three row orbits and 343,409 distinct length-five orbits. The remaining 1,409 length-three orbits cannot be covered by more distant centers. This rules out that packing, not other choices of length-four centers.

**The fixed-center branching collapses to one choice.** Projecting onto the ordered preimages of \(13,14,15\) gives a coverage matrix with diagonal 78 and off-diagonal row sum 42. It is invertible, so each tuple contains exactly \(13!/240=25{,}945{,}920\) even centers. This is divisible by 13. In each of the three even tail phases, nonfixed centers occur in orbits of size 13, so its fixed-center count is also divisible by 13. There are exactly 13 fixed centers, one in each \(h^iS_3\). Thus after pinning the identity they are precisely \(1,h,\ldots,h^{12}\).

**An explicit local certificate survived exhaustive testing.** For each of the inverse tail 3-cycles, there are exactly 597,696 ways to cover its nine length-three neighbor orbits without any duplicate odd product. Every way uses four center orbits, covering those nine orbits as \(3+2+2+2\). For the two roots together, exactly 312,724,279,296 of 357,240,508,416 ordered assignment pairs are compatible; every first assignment has at least 515,614 extensions.

One compatible pair has these eight length-four representatives. Hex digit \(i\), counting from the right starting at zero, is the image of \(i\):
```text
dfe0ba987654c213  01ecba98765432fd  df01ba98765432ce  dfe45a9876bc3210
edf2ba987c543610  02fcba9876543d1e  ed0bca987654321f  edf13a987654b2c0
```
Take all 13 conjugates under \(h\) of each word and add the 13 fixed centers. Swapping every pair of input positions in each resulting word gives **117 centers and 14,040 distinct odd products**, covering every transposition neighbor of both \((13\,14\,15)\) and \((13\,15\,14)\). This is a partial certificate, not a tiling.

The negative evidence is strongest against **additional symmetry**: all 14 tested normalizer restrictions left a length-three row with no admissible center. For example, the multiplier \(x\mapsto2x\bmod13\), fixing the tail, fixes the row \((0\,14\,13\,15)\). Its unique correcting swap would have to be multiplier-fixed, hence internal to those four points. Every such swap gives a forbidden length-two center. Without that extra symmetry, a separate packing put a 5-cycle parent on every one of the 140 quartet orbits, avoiding all-edge branches without assuming equal endpoint vectors. The attempt to combine quartet pins with the explicit two-root packing failed during seeding, before the next-layer test. No complete length-three cover or extension through length 15 was certified.
