REPORT:

**No counterexample exists in the tested families.** Across the five §6.2 templates, the exact computation excluded all 508 fiber placements: 5 singleton lifts, 66 placements of one triple fiber, and 437 placements of two double fibers. The exclusion covers arbitrary real heights and allows planar parallel classes to split. Every noncoplanar lift tested has an odd **line** direction, hence an odd plane direction by Proposition 2.2. Every coplanar lift has \(m_S=1\) at its plane normal.

| Template | Singleton free parameters after forced equations | Singleton search nodes | Two-double placements surviving width equations | Search nodes per surviving placement |
|---|---:|---:|---|---:|
| \(S_8\) | 0 | 1 | None | — |
| \(S_{10}\) | 1 | 2 | \((8,9)\) | 6 |
| \(S_{14}\) | 2 | 3 | None | — |
| \(S_{16}\) | 3 | 4 | \((14,15)\) | 8 |
| \(S_{18}\) | 4 | 11 | \((14,15),(16,17)\) | 25 each |

Indices are zero-based in the paper’s listed order. **No triple-fiber placement survived the width equations.** In a planar direction containing exactly two chords, orient both along the same primitive vector and write their lengths in primitive steps as \(s,t\). Their maximum lifted slopes must agree, as must their minimum slopes: otherwise one extreme is attained by exactly one spatial pair, giving \(m_S=N-1\) at a generic perpendicular normal. Subtracting the extreme-slope equations gives
\[
t(w_i+w_j)=s(w_k+w_l),
\]
where \(w_i\) is the fiber width. The five width matrices had exact ranks \(7,7,10,11,12\); testing for widths positive exactly on the enlarged sites left only the four placements listed above.

For the remaining height spaces, the search grouped chords in each planar direction by their symbolic lifted slope \(v=(h_j-h_i)/s\). The occupied-line count for \(v\) is the number of connected components of its chord graph, including isolated points. If that count is odd, every repair must satisfy \(v=v'\) for another slope in the **same** planar class. Branching on those exact linear equations therefore misses no exceptional real heights. The nine searches visited **85 nodes**. All 33 leaves forced either coplanarity (7) or coincident points in a prescribed double fiber (26). No noncoplanar branch survived to require cross-product plane tests.

For a concrete odd-plane certificate, the forced singleton equations for \(S_{10}\), after pinning the first three heights, leave only \(h_8=-t,\ h_9=t\), with all other heights zero. For every \(t\ne0\), the normal \(u=(t,20t,-2)\) gives the distinct dot products
\[
t\{-20,-17,-4,0,2,6,19,22,40\},
\]
so \(m_S(u)=9\) exactly. At \(t=0\), the vertical normal gives \(m_S=1\).

The proposed grid-lift route is **ruled out for these multiplicities**. This supports a positive answer to Question 1.1 on the tested families, not a proof in general.
