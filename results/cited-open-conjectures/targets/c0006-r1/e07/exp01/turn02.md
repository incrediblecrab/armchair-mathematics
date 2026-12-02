REPORT:

**\(R_{\mathrm{ord}}(\mathrm{MC}_5,\mathrm{AP}_6)=23\).** No 23-vertex avoider exists. The conjecture is correct for \((5,6)\); this does not settle it for other parameters.

At 22 vertices, direct enumeration of the supplied colouring found **0 red \(\mathrm{MC}_5\)** among 26,334 five-tuples and **0 blue \(\mathrm{AP}_6\)** among 74,613 six-tuples. Duplicating vertex 14 as a blue twin gave the best branching hint: 0 red cycles and 3 blue paths. No hint edge was fixed.

At 23 vertices, all 253 edge colours were free. The CNF forbade a red edge closing two increasing red two-edge paths joined at their middle vertex. It also forbade a blue \(be\) with both an outer witness \(a<b<e<f\) and an inner witness \(b<c<d<e\): together these give exactly the blue traversal \(a,f,b,e,c,d\). Conversely, every forbidden copy supplies the corresponding witnesses, so the encoding excludes no avoider.

The unrestricted CNF (1,288 variables, 4,802 clauses) was **UNSAT**. An independent reverse-unit-propagation checker verified 306,507 additions and derived the empty clause. CNF SHA-256: `6b9169c6b3c42358d26f4718c6398e0abfe13ac99fc4c27b340d7c249e8beae8`. Checked proof-prefix SHA-256, including the empty clause: `9101bed600b5168cb217bfe4487eff52ed3fc6684973f2faef5f373306bcae63`.
