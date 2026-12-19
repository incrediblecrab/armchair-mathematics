REPORT:

**Neither staggered-cut tier yields a counterexample at \((k,n)=(3,15)\).** Among strongly 3-connected completions with no \((3,3)\) vertex, the exact minimum number of **dispensable** arcs—arcs \(e\) for which \(D-e\) remains strongly 3-connected—is **15 in the fixed-interior tier** and **12 in the free-interior tier**. Minimality requires zero.

**Fixed tier.** I enumerated all 859,950 ordered cuts with a two-vertex separator. The 3,425 distinct crossing sets containing no mandatory arc reduced to 124 inclusion-minimal connectivity constraints. To exclude at most 14 dispensable arcs, I split their counts into arcs touching the left interior, arcs touching the right interior, and terminal-to-terminal arcs. Up to reversal and bag exchange, the caps \((5,*,*)\), \((6,6,2)\), \((6,7,1)\), \((7,7,0)\), and \((6,8,0)\) cover every total at most 14. All five were UNSAT, with **91,789 proof additions** checked by unit propagation. This exclusion did not require the two planted arcs to be heavy.

**Free tier.** All six arcs \(z\to P_1\) and \(Q_2\to z\) are present **and dispensable** in every admissible completion. Allowing even one of them to be absent or to have a separator was UNSAT (264 checked proof additions). Allowing at most five *further* dispensable arcs was also UNSAT (9,671 checked additions). Thus the planted cuts protect their intended arcs but cannot protect the terminal arcs.

Both bounds are attained. The following are outgoing-neighbor masks: bit \(v\) in entry \(u\) denotes \(u\to v\). Vertices \(0,\ldots,5\) and \(6,\ldots,11\) are the two interiors; \((a,b,z)=(12,13,14)\). In the fixed tier each interior uses private label order \(1,2,3,4,5,7\); in the free tier each lists its \(P_i\) triple before its \(Q_i\) triple.

| Attainer | Outgoing masks, in vertex order | Critical / total arcs |
|---|---|---:|
| Fixed | `4120, 52, 12297, 28676, 4130, 19, 14592, 27648, 8832, 8512, 10432, 25728, 546, 769, 1919` | 43 / 58 |
| Free | `14, 4101, 19, 4145, 24616, 20504, 1408, 832, 4288, 19520, 27136, 26112, 262, 2528, 135` | 42 / 54 |

Both graphs passed **all 121** deletions of zero, one, or two vertices. For each arc \(u\to v\), I removed it and tested whether any such deletion avoiding \(u,v\) made \(v\) unreachable from \(u\). This verifies the critical-arc counts directly from the definitions. The construction is therefore ruled out in both specified tiers; the computation does not exclude other 15-vertex digraphs or settle the \(k\ge3\) question.
