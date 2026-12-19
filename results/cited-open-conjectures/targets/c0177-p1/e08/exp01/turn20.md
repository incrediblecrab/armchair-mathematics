REPORT:

No counterexample was found. **Every non-Petersen closure through composition depth two was colourable**, in every port order. The recursive incompatibility hypothesis is also ruled out at arbitrary depth for a seven-seed subfamily, but not for unrestricted mixtures of all nine seeds.

The seeds were the bare vertex, Petersen minus one vertex, and NetworkX Graph Atlas fragments 7, 43, 572, 574, 576, 577 and 578, with their degree-two vertices as ports. The bare vertex reproduced Petersen and was UNSAT in all six cap orders. Every other seed passed. At depth one, even the most restrictive composition admitted 22 of the cap’s 37 simultaneous clearance profiles. Through depth two, the computation covered **5,060,848,135,484,930,832 ordered constructions with a composed root**, counting layouts rather than isomorphism classes.

The test retained the three port colours and their simultaneous capped distances to colours C and D from a *single* extendible colouring. It checked forbidden paths using one, two or three joins, including coincident bare ports. One triple failed a restricted test that prohibited D ports; its expanded 18-vertex graph instead had the full-distance colouring `ABCABCDBAABDBBBCAA`. A separate calculation covered all 1,295,029 residual ordered minimal triples, so the depth-two conclusion does not rely on that one witness.

**At arbitrary depth**, excluding the bare vertex and the triangle (Atlas 7) left seven seeds for which the computation reached a fixed point: 128 simultaneous boundary requirements, with 72 maximal ones and 12 compatible maximal cap profiles modulo exchanging A and B. The same induction covered 1,347 of 1,644 tested rooted Hamiltonian deletion types through base order 14. The other 297 failed the *substitution test*, not the colouring test. Three depth-three constructions from the hardest residual types each had 234 vertices; all 18 cap-order checks produced colourings with minimum same-colour distances exactly \((2,2,3,4)\).

The evidence favours colourability. Neither the unrestricted recursive hypothesis nor the paper’s general question is settled.
