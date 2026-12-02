REPORT:
No counterexample occurred in the 32 tested \(k=4\) templates. Of 33,929 degree-feasible completions, 25,308 passed the heavy-forest test and 24,912 passed all 1,351 vertex-deletion checks. In **every** strongly 4-connected completion, **all 14 heavy arcs were removable**: after deleting each arc \(x\to y\), four internally vertex-disjoint \(x\to y\) paths remained.

The short-path test alone gave a different picture. For \(j=2,3,\ldots,13\), the numbers of strongly 4-connected completions in which exactly \(j\) heavy arcs lacked four disjoint **three-step** replacements were, respectively,
`7, 175, 1175, 3547, 5864, 6066, 4494, 2444, 891, 215, 33, 1`.
No completion reached \(j=14\). The exact separator count was **zero in every bin**.

The unique \(j=13\) completion illustrates the distinction. Label \(P=0,\ldots,9\) and \(Q=10,\ldots,19\); bit \(i\) of each row denotes an arc to vertex \(i\) of the opposite part, indexed locally from zero. The directional row masks are:

- \(P\to Q\): `(43,92,27,23,15,740,961,944,484,794)`
- \(Q\to P\): `(54,85,30,29,27,684,331,930,961,992)`

It passed \(1,20,190,1140\) connectivity checks for deletion sizes \(0,1,2,3\), respectively. Yet after deleting \(5\to12\), four replacement paths have interiors `(15,3)`, `(16,1)`, `(17,8)`, and `(19,6,10,4)`. These interiors are pairwise disjoint, so no three deleted vertices can block all four paths. This certifies **nonminimality**, not a counterexample.

The tested templates are exhausted. The obstruction was minimality, not connectivity: even suppressing short replacements for 13 of 14 heavy arcs produced no critical heavy arc. This does not exclude other block choices or settle the general \(k\ge3\) question.
