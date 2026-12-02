REPORT:

**The seven-by-eight fork is excluded at every heavy-arc count, not just \(h=12\).** With the prescribed cross arcs and exactly one internal successor for \(b_3\), every strongly 3-connected completion without a \((3,3)\) vertex has a removable heavy arc **inside the seven-vertex block**. Neither block was assumed to be a degree class.

At \(h=12\), one completion passed all 121 vertex-deletion checks. All seven prescribed cross arcs were critical, but only one was heavy; all eleven internal heavy arcs were removable. Thus the planted cuts achieved their purpose without making the completion minimal.

The exhaustive obstruction was local. For each heavy arc \(u\to v\) inside the seven-vertex block, criticality requires a cut \(L,S,R\) with \(|S|=2\) and \(u\to v\) the sole \(L\to R\) arc. I enumerated cuts blockwise, obtaining 20,048 connectivity clauses, of which 531 were inclusion-minimal. I then required a possible witness for every internal heavy arc of the seven-vertex block, **without requiring those witnesses to agree on the eight-vertex interior**. Every genuine counterexample would satisfy this relaxation. It was UNSAT: 6,044 clauses, with the empty clause independently verified after 10,981 RUP additions. Proof SHA-256: `51cdaf790e82db09d9668c67dcb119320da48035a30fa561c18a6b93617a4402`.

This closes the specified fork, not the unrestricted \((3,15)\) degree profiles. It supplies no counterexample to the proposed \(k=3\) analogue.
