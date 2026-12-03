REPORT:
**No counterexample.** All 576 pentagon-network wirings and all 331,776 Petersen-core-network wirings admit a \((1,1,2,3)\)-packing colouring. This rules out the proposed shared-neighbour families as counterexamples; it does not settle the general question.

A survivor is a labelled colouring of **all four** pentagons or cores that extends simultaneously to every cap, counted once regardless of how many extensions it has.

| Network | Wirings | Assignments per wiring | Joint survivors per wiring, min–max | Wirings attaining min |
|---|---:|---:|---:|---:|
| \(K_{4,5}\), 90 vertices | 576 | 40,960,000 | 4,142,848–4,687,866 | 32 |
| \(K_{4,4}\), 88 vertices | 331,776 | 136,048,896 | 37,900,702–39,073,088 | 16,384 |

The distance-three obstruction mattered: omitting the two-seam check would falsely accept **3,307,736–3,616,904** additional core assignments per wiring. The exact join enforced both the nearest-colour inequality across each seam and the prohibition on colour 3 at both external mates of adjacent ports. These checks exhaust paths of length at most three because the seams form a matching. Even forbidding colour 3 on all four pentagons left 8,436–8,518 joint survivors per wiring.

**Explicit certificate at the pentagon minimum.** With cap ports ordered \((1,3,8,9)\), take \((\sigma_0,\ldots,\sigma_4)=({\tt 0123,1230,2301,0213,0321})\), each written in image order. Colour the four pentagons in position order and the five caps in vertex order \(0,\ldots,13\), respectively:

```text
03102 01312 12301 02110
21011302031001 21002130011010 21002310011010 21312130001010 21312130001010
```

The minimum same-colour distances measured in the intact graph are **\((2,2,3,4)\)**, strictly exceeding \((1,1,2,3)\) in every class.
