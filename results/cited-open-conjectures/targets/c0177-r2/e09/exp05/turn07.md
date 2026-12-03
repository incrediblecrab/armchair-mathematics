REPORT:
No counterexample. Both prism seeds, all 14,400 theta wirings, and all 5,184 cap wirings admit an unrestricted \((1,1,2,3)\)-packing colouring. The local-replacement hypothesis is ruled out for these graphs; the general question is not settled.

A **survivor** is a labelled joint colouring of all unchanged pentagons that extends to the whole graph. Different extensions count once; the two independent colours are distinguished. The SAT test and projection counts used distances in the intact graph.

| Family | Labelled wirings | Isomorphism classes | Survivors per graph, min–max |
|---|---:|---:|---:|
| Prism, last row `01234` | 1 | 1 | 3,016,514 |
| Prism, last row `01324` | 1 | 1 | 3,013,328 |
| Theta, four unchanged pentagons | 14,400 | 150 | 5,626–6,152 |
| Cap, six unchanged pentagons | 5,184 | 171 | 863,922–1,571,480 |

For **both prism seeds**, every nonempty subset of the six prisms occurs as exactly the set containing colour \(B\), but the empty subset never occurs. Forbidding \(B\) in all six prisms therefore gives a false negative on both seeds.

The theta minimum occurs for port images `01234` at vertex 0 and `10432` at vertex 5, numbering \(u,v,w,y,z\) as \(0,\ldots,4\). Independent projected SAT enumeration found exactly **340, 3,176, 2,052, 58** survivors with respectively **4, 5, 6, 7** vertices coloured \(A\) or \(B\) on the unchanged pentagons. These sum to 5,626.

The cap minimum occurs when both triple bundles retain copy 1 (zero-based). In each bundle \(ij\), attach the cut ends \(i_0,j_0,i_2,j_2\), in that order, to cap ports `1,3,9,8`. A full colouring, in pentagon port-number order followed by local vertex order \(0,\ldots,13\) in the `05` and `23` caps, is `11002 01021 10013 13010 20101 01013 23110012100113 02021310111020`. Its four class minimum distances are **2, 2, 3, 4**, and it uses exactly one \(A\) or \(B\) per pentagon. Thus the original skeleton’s seven-hit lower bound does not survive even in the cap wiring with the fewest extensions on the core.
