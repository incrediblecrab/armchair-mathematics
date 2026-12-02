REPORT:
**No counterexample exists in any of the three tested interval families.** At the conjectured value \(C(5,7)=27\), every colouring with red monotone path height at most two in each specified interval contains a red \(\mathrm{MC}_5\) or a blue \(\mathrm{AP}_7\). All three SAT instances were UNSAT; an independent reverse-unit-propagation checker verified each proof to a root-level contradiction.

| Consecutive interval sizes | Red perimeter clauses | Verified nonempty RUP additions | Proof SHA-256 |
|---|---:|---:|---|
| (9,9,9) | 34,992 | 938,631 | `426eded0a32391625509d47e1898bd971823812c0c6c8b4d4b4e8220ae5fe08e` |
| (8,10,9) | 34,380 | 1,149,612 | `f40cf70cff61514e0d898061f24c7274009a21272fbf22bc0d6a71414c89876f` |
| (10,8,9) | 34,380 | 474,772 | `ff64a40be14f872c9caa76c618555d079387294b4a0c1433524e1c79946aeff6` |

No cross-edge colour was fixed. The height restriction forces any red \(\mathrm{MC}_5\) to use the three intervals with occupancies \(2,2,1\) in some order; each corresponding clause forbade only its five perimeter edges. For \(a<b<c<d<e<f<g\), the blue traversal tested was \(a,g,b,f,c,e,d\). Expanding the path encoding recovered all **888,030** seven-tuples exactly once.

The specific construction hypothesis is ruled out, not merely unsuccessful in search. The result is consistent with Conjecture 4.13 but does **not** establish \(R_{\mathrm{ord}}(\mathrm{MC}_5,\mathrm{AP}_7)=27\): other interval sizes and unrestricted colourings were not tested.
