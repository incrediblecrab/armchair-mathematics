REPORT:

**No counterexample exists among the connected cyclic two- or three-sheeted covers of Petersen.** All 791 nonzero shift assignments produced a verified \((1,1,2,3)\)-packing colouring. Setting the spanning-tree shifts to zero leaves six free shifts; for \(p=2,3\), every nonzero assignment generates the full sheet group. The counts exhaust the family but do not distinguish isomorphism classes.

| Sheets | Assignments verified | Lifted pentagons : number of assignments |
|---|---:|---|
| 2 | 63 | 0: 1, 8: 15, 12: 32, 16: 15 |
| 3 | 728 | 0: 20, 3: 24, 6: 60, 9: 160, 12: 210, 15: 144, 18: 80, 24: 30 |

The test required more than hitting pentagons: each accepted pair of disjoint 2- and 3-packings left a **bipartite** remainder. Every same-colour pair was then checked against its distance in the full lift. As a negative control, the two singleton packings in Petersen itself always missed at least two of its twelve pentagons.

**Explicit maximum-pentagon witnesses:** give \(15\to24\) shift \(+1\) and every other edge shift zero. In lexicographic base order \(12,13,14,15,23,24,25,34,35,45\), each group below lists colours in sheet order starting at zero. Digits `0,1` denote the independent classes; `2,3` denote the respective packings.

- **2 sheets, 16 pentagons:** `33 12 21 02 10 01 00 11 10 01`
- **3 sheets, 24 pentagons:** `333 112 211 002 120 021 000 111 100 001`

Even maximum pentagon retention did not obstruct colouring. This rules out the proposed family as a source of counterexamples, not the possibility of a counterexample elsewhere.
