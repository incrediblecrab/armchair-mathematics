REPORT:

**No counterexample.** For the five-pole ring with F in sectors 0 and 2, all ten pole words extend to **all 120 labeled rainbow cone colorings**. Every pole next to a repeated distance-two color can see not just three colors, but all four. This rules out the proposed obstruction, not counterexamples to Conjecture 1.4 in general.

I tabulated each attached sector with poles normalized to \(0,1\), retaining the inner-tip color \(d\) and the actual neighbor-color masks at both poles and \(d\). For \(d=0,1,2,3\), the plain sector had **14, 14, 13, 13** distinct signatures; the guarded length-two F sector had **4, 4, 8, 8**. Joining these signatures to the cone gave the following witnesses. Indices start at zero.

| Pole words | Intervening pole | Color repeated on its two flanks | Colors seen at that pole |
|---|---:|---:|---|
| `01012`, `01021`, `01023` | 1 | 0 | `0123` |
| `01201`, `01202`, `01203` | 4 | 0 | `0123` |
| `01212`, `01213` | 2 | 1 | `0123` |
| `01231` | 0 | 1 | `0123` |
| `01232` | 3 | 2 | `0123` |

**Rebuildable certificate:** take pole word `01012`, hub color `1`, and tip words \(a_i b_i c_i d_i\) equal to `0232`, `1233`, `0232`, `1030`, `2133` in sector order. In each F identify `0283` with \(p_i,b_i,p_{i+1},c_i\). Color F vertices 0–8 by `032320021`, use midpoint colors `1,0` in the ordered holes `0173,1487`, and color all eight path guards in each F `0`. On the resulting **56 vertices and 155 edges**, exactly **43 vertices see three colors and 13 see four**; all five poles see four. All five cone faces and all five shoulder faces are rainbow, so this same certificate extends to all **1,024** subsets of those ten guards by assigning each new guard its face’s missing color.

The obstruction fails for a local reason: **every pole touches a plain sector**. With pole colors \(P,Q\), put \(P\) on \(a\) and the two colors outside \(\{P,Q\}\) on \(b,c\). Both poles then see three colors from that sector alone. The repeat on the other side of a pole cannot take its third color away.
