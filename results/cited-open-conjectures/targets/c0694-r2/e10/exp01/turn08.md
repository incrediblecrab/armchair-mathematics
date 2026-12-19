REPORT:

The ten-part clique exists, and the same projective-packet construction fills all 110 fibers sharing five fixed images. **No counterexample was found.** With four fixed images, the largest verified packing filled 780 of 1,320 fibers; that is a construction, not an upper bound.

| Fixed initial images | Seven-image fibers filled | Even centers | Distinct transposition–center products in \(S_{16}\) |
|---:|---:|---:|---:|
| 6 | 10 of 10 | 15,120 | 1,814,400 |
| 5 | 110 of 110 | 166,320 | 19,958,400 |
| 4 | 780 of 1,320 | 1,179,360 | 141,523,200 |

**Reconstructing the 110-fiber packing takes two seeds.** Fix five letters and label the remaining eleven \(0,\ldots,10\). Let \(H\) fix \(0,1\) and act as \(\mathrm{P}\Gamma\mathrm L(2,8)\) on \(2,\ldots,10\), identifying these in order with the binary polynomial representatives \(0,\ldots,7\) modulo \(z^3+z+1\), followed by \(\infty\). Let \(K\) consist of the maps \(x\mapsto 3^i x+b\bmod 11\), \(0\le i<5\), \(b\in\mathbb F_{11}\). Take all \(hpk\), multiplying left to right, for the two image-list seeds
```
(0,1,2,3,4,5,7,6,9,8,10)
(0,2,1,3,4,6,9,5,8,7,10)
```
The product check gave exactly 9,147,600 distinct products with the 55 internal transpositions. The other 65 transpositions per center cannot cause collisions: the product of two distinct transpositions involving a fixed letter in their combined support moves that letter, whereas every center difference fixes it. For the 780-fiber packing (Turn 5, `outer diagonal point A5`), the independent check counted \(780\cdot66=51,480\) distinct internal product cosets of \(H\), each of size 1,512.

**The local gluing idea works, but two highly symmetric extensions are ruled out.** On twelve active letters, transitive \(M_{11}\) target symmetry allowed at most one 504-center \(\mathrm{PSL}(2,8)\) subpacket per fiber, even with independent source charts; three are required. For the \(\mathrm{PSL}(2,11)\) target action, every relative source chart outside the subpacket group’s normalizer gave zero compatible pairs. With a common chart, for either parity one of the two prefix orbits had no compatible pair at all. These exclusions depend on the target symmetry; the translation-only search was incomplete.

A tiling requires \(14!=87,178,291,200\) even centers with distinct products. The local packings therefore neither refute the conjecture nor establish it.
