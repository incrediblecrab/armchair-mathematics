REPORT:

**No counterexample in the completed census.** All 23 dual graphs had odd girth exactly 7. The largest certified fractional chromatic number was **\(12/5\)**, attained twice and exactly \(1/10\) below the conjectured \(5/2\).

| Triangulation vertices | Heptagons | Duals with \(\chi_f=7/3\) | Duals with \(\chi_f=12/5\) |
|---:|---:|---:|---:|
| 12 | 4 | 1 | 0 |
| 13 | 4 | 0 | 0 |
| 14 | 4 | 8 | 1 |
| 15 | 4 | 9 | 1 |
| 15 | 6 | 3 | 0 |

The enumeration was exhaustive up to isomorphism. Each target triangulation reduces to \(K_4\) by deleting a degree-3 vertex or replacing a degree-4 vertex by a missing diagonal of its link. These operations never increase surviving degrees. At most seven vertices initially exceed degree 4, whereas a sphere triangulation of minimum degree 5 needs at least twelve vertices by Euler’s formula. The search reversed both operations and deduplicated rotation systems up to reflection. For each dual, parity BFS checked odd girth, and integer arithmetic verified matching fractional-coloring and independent-set weight certificates after LP reconstruction.

**Rebuildable maximizer.** Take the union of the following paths on vertices \(0,\ldots,23\), counting repeated edges once:

```text
0-2-1-12-11-4-3-0    13-14-15-12-11-18-17-13    0-13
1-5-8-9-4            2-6-7-10-3                 5-6    8-7    9-10
14-22-23-16-17       15-21-20-19-18             22-21  23-20  16-19
```

Give weight 1 to the twelve vertices in the first row and 0 elsewhere. Their induced graph is \(K_4\) with four cycle edges replaced by three-edge paths and the two diagonals left intact. An independent set takes at most two branch vertices. If it takes two, they block both internal vertices of their connecting path; if it takes at most one, it takes at most one internal vertex per path. Thus \(M=5\), attained by taking one branch vertex and one internal vertex per path. This gives the lower bound \(12/5\).

For the matching upper bound, these twelve hexadecimal masks are independent sets, with bit \(v\) denoting vertex \(v\). Every vertex occurs at least five times, so retaining any five colors per vertex gives a \((12:5)\)-coloring.

```text
528d43 aa4553 4a8a43 155551 aa50b1 255514
553434 a432ac 51aaac 88aaac 55a14a aa4a8a
```

Multiple heptagons can therefore raise \(\chi_f\) above the single-heptagon value \(7/3\), but none of the six-heptagon examples did. The proposed size range is exhausted without a violation; this does not settle the conjecture outside it.
