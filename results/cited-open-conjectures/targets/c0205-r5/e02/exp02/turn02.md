REPORT: No counterexample exists for \(k=3\) in the connected bidirected-cubic-plus-oriented-perfect-matching family at orders 10 and 12. Strong connectivity was not the obstruction: **4,528 orientations were strongly 3-connected and had every matching arc critical, but none had every heavy base arc critical.** This excludes the tested family at these orders, not the higher-\(k\) analogue in general.

| Exact enumeration | \(n=10\) | \(n=12\) |
|---|---:|---:|
| Connected cubic bases up to isomorphism | 19 | 85 |
| Bases admitting an eligible perfect matching | 2 | 17 |
| Eligible perfect matchings | 228 | 11,912 |
| Orientations tested | 7,296 | 762,368 |
| Strongly 3-connected orientations | 768 | 254,096 |
| Strong orientations with every matching arc critical | 320 | 4,208 |
| Minimum dispensable heavy base arcs among those | 9 | 8 |

Counts use one labeled representative per base, without identifying orientations under its automorphisms. The eligibility screen is necessary: if no deletion of at most two other vertices separates a matching pair in \(B\), the bidirected base always supplies a replacement path for that arc.

**Sole-crossing witnesses.** Among strong orientations, the histograms below give the number of orientations with exactly \(j\) witnessed arcs of the indicated kind, starting at \(j=0\). For every \(|S|\le2\), the test checked directed cuts of the components of \(B-S\). To find a sole crossing belonging to a base edge \(uv\), it also checked cuts of the components of \((B-uv)-S\) separating \(u\) and \(v\).

| Witnessed arcs | \(n=10\) histogram | \(n=12\) histogram |
|---|---|---|
| Matching arcs | \(0,0,64,192,192,320\) | \(20736,87552,64064,26496,38688,12352,4208\) |
| Heavy base arcs | \(624,144\) | \(220448,31312,2248,80,8\) |

**Rebuildable near miss.** Take the 4-cycle \(0,5,11,6,0\), a \(K_4\) on \(\{1,2,7,8\}\) missing edge \(\{2,7\}\), and a \(K_4\) on \(\{3,4,9,10\}\) missing edge \(\{4,9\}\). Add edges \(\{0,9\},\{5,4\},\{6,7\},\{11,2\}\). Bidirect the result and add the matching \(1\to0,\ 2\to9,\ 3\to6,\ 4\to7,\ 5\to8,\ 11\to10\). Direct reachability passed all 79 vertex-deletion sets. All six matching arcs were critical, but none of the eight heavy base arcs was. For example, after deleting \(S=\{5,6\}\), the matching arc \(4\to7\) is the sole exit from \(\{0,3,4,9,10\}\). In contrast, the base arc \(1\to7\) has three internally vertex-disjoint replacements:
\[
1\to8\to7,\qquad 1\to0\to6\to7,\qquad 1\to2\to9\to3\to4\to7.
\]
At least one survives every deletion of at most two other vertices, certifying that \(1\to7\) is dispensable.
