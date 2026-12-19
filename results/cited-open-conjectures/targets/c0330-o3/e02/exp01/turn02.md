REPORT:

**No counterexample has disjoint omitted sets at \((k,s,m)=(6,4,11)\).** Any 15-vertex \(K_4\vee P_6\)-saturated graph with fewer than 60 edges must have intersecting omitted sets for every pair of witnesses to distinct repairs. This rules out the hypothesis, not the conjecture.

The benchmark is \(6+4\cdot11+\operatorname{sat}(11,P_6)=60\), since \(\operatorname{sat}(11,P_6)=11-\lfloor11/10\rfloor=10\). For disjoint omissions, the two witnesses force every edge of their union except the two marked repairs. Enumerating up to relabeling, path reversal, and witness exchange gave **295** budget-admissible placements with \(|M|=44\) and **66** with \(|M|=45\). These allow only 58- or 59-edge hosts.

| Host edges | Marked constructions | Passed cross-edge filter | Already contained target | Target-free but failed a repair | Saturated |
|---:|---:|---:|---:|---:|---:|
| 58 | 41,250 | 150 | 73 | 77 | 0 |
| 59 | 2,055,670 | 6,778 | 5,601 | 1,177 | 0 |

The filter is necessary: every target edge lies in a \(K_6\), so a missing cross edge needs at least four common neighbors before repair. Only six witness-pair placements survived this filter even before removing the marked edges; in all six, the witnesses had the same four centers. For every surviving marked construction, the exact test searched for a four-clique with a simple six-vertex path in its common neighborhood. As a control, the 60-edge benchmark host was target-free and passed all **45 of 45** missing-edge repairs.
