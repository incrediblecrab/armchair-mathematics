REPORT:

**All 35 three-lobe graphs admit a \((1^2,2^4)\)-packing edge-coloring.** The bridge-incompatibility hypothesis is ruled out for this family. For every rooted lobe, all \(6\cdot5\cdot4=120\) ordered triples of distinct colors on \((xh,xu,xv)\) extend to a valid coloring, including for subdivided \(K_{3,3}\). Each of the 35 graphs has exactly **136,512 compatible triples of boundary records**, counting named colors and fixed lobe positions, not internal colorings.

**Rebuildable certificate.** Colors `0,1` are ordinary; `2,3,4,5` are strong. In each base graph on vertices \(0,\ldots,n-1\), replace the listed edge \(uv\) by \(ux,xv\), where \(x=n\), and add the bridge \(xh\), where \(h=n+1\). Each string gives one color per edge in lexicographic order of endpoint pairs, smaller endpoint first.

| Base graph | \(uv\) | Color string |
|---|---|---|
| \(K_4\) | \(0,1\) | `50101342` |
| \(K_{3,3}\), parts \(012\) and \(345\) | \(0,3\) | `04102115032` |
| Prism, triangles \(012\) and \(345\), rungs \(03,14,25\) | \(0,1\) | `50141312302` |
| Same prism | \(0,3\) | `40150110322` |
| Petersen, outer cycle \(0,1,2,3,4\), spokes \(i(i+5)\), inner step two modulo five | \(0,1\) | `40114302150310152` |

Every row has boundary record \((2,1,3)\). Take any three rows, allowing repeats, and identify their vertices \(h\). On the first lobe, change only the bridge to `0`. On the second, swap `0` and `1` throughout and change its bridge to `1`. Leave the third unchanged. The bridges now have distinct colors `0,1,2`. The only internal edges in the other lobes within distance two of bridge `2` are their edges at \(x\), and none has color `2`.

The resulting coloring was checked on the full line graph of **each of the 35 graphs**: no equal ordinary colors at distance one and no equal strong colors at distance one or two. This eliminates the family, not the general conjecture. The separate \((1,2^7)\) question is answered positively by [9].
