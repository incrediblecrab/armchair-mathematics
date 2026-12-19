REPORT:

**No counterexample exists at modulus 35.** Every one of the 15,017 affine/complement classes with \(3H>2\) admitted a verified binary basis certificate. Together with the mean bound for the other 20,453,786 classes, this gives \(M_{35}(B)=2^{35-|B|}\) for every \(B\subseteq\mathbb Z/35\). The general conjecture remains open.

The enumeration is exhaustive: if every translate distinct from \(B\) adds at least six points, then \(H\le 34/64<2/3\). Thus every survivor has a shift with 2–10 change edges, normalizable to \(t=1,5,\) or \(7\). The raw labelled counts matched the generating-function coefficients in all 15 cases:

| Shift | 2 changes | 4 changes | 6 changes | 8 changes | 10 changes |
|---|---:|---:|---:|---:|---:|
| 1 | 1,190 | 104,720 | 3,246,320 | 47,071,640 | 367,158,792 |
| 5 | 3,360 | 146,720 | 3,435,040 | 46,420,640 | 365,953,952 |
| 7 | 8,960 | 273,280 | 4,748,800 | 51,587,200 | 361,760,000 |

The order-7 equivariant search certified **15,009** classes; the order-5 search certified the remaining **8**. Independent elimination checked all **525,595** translate ranks and all **525,595** complementary ranks using the dual certificates. No unrestricted search or second-pin split was needed.

The symmetry was used only to **find certificates**, not to restrict families. Full rank on every translate means that two distinct strings in the same row-space coset differ somewhere on every translate of \(B\). Their intersection therefore contains none. An arbitrary valid family takes at most one string per coset, giving the upper bound \(2^{35-|B|}\); the family of all supersets of \(B\) attains it.
