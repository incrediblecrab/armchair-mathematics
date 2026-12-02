REPORT: The cubic-core hypothesis is ruled out at orders 10 and 12. No strongly 3-connected survivor had all its matching arcs critical, and none had even one critical heavy core arc. This excludes the specified family at these two orders, not at larger orders, and does not settle the general \(k=3\) question.

| Order | Unlabeled cubic cores | Cores with an eligible perfect matching | Eligible oriented matchings | Heavy arcs form a forest | Also strongly 3-connected |
|---:|---:|---:|---:|---:|---:|
| 10 | 21 | 2 | 7,296 | 336 | 0 |
| 12 | 94 | 22 | 1,095,680 | 31,192 | 40 |

The counts include disconnected cores; orientations are counted on one labeled representative per core. For every deletion set \(S\) of size at most two, I tested each nonempty proper surviving side \(X\): zero exits disprove strong connectivity, and a sole exit certifies that individual arc as critical. All 40 survivors used the same connected core. Of their six matching arcs and four heavy core arcs, **16 survivors certified exactly \((1,0)\)** and **24 certified exactly \((2,0)\)**, respectively.

A best survivor is rebuilt by bidirecting four triangles on \((0,4,5),(1,2,3),(6,7,8),(9,10,11)\) and the six edges \(0–6,1–7,2–8,3–9,4–10,5–11\). Add the matching \(0\to1,4\to2,5\to3,6\to10,7\to9,8\to11\). It passes all 79 deletion sets and has no \((3,3)\) vertex. Its two critical heavy arcs have these exact witnesses:

| Sole exit | Deleted set \(S\) | Exit side \(X\) |
|---|---|---|
| \(4\to2\) | \(\{0,3\}\) | \(\{4,5,9,10,11\}\) |
| \(8\to11\) | \(\{6,9\}\) | \(\{1,2,3,7,8\}\) |

The other eight heavy arcs are removable. For example, after removing \(4\to10\), the paths \(4\to0\to6\to10\), \(4\to5\to11\to10\), and \(4\to2\to3\to9\to10\) have disjoint interiors. No two vertex deletions avoiding the endpoints can destroy all three, so this graph fails minimality.
