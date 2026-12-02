REPORT:

The downward-failure hypothesis is false: an unrestricted SAT model on 22 vertices avoids both targets. Thus \(R_{\mathrm{ord}}(\mathrm{MC}_8,\mathrm{AP}_4)\ge 23\). This matches the conjectured lower bound but does not prove equality.

**Colouring.** Partition \([22]\) into consecutive blocks of sizes \(2,3,3,3,3,3,3,2\). Colour all within-block edges blue. Also colour \((1,3),(1,4),(1,21),(2,21),(2,22),(20,22)\) blue, together with \((b,b+1),(b,b+2)\) for \(b\in\{5,8,11,14,17\}\). All other edges are red.

**Exact certificate.** Direct enumeration, independent of the SAT role variables, found **0 red \(\mathrm{MC}_8\)** among all 319,770 increasing 8-tuples, checking the seven consecutive edges and the closing edge. It found **0 blue \(\mathrm{AP}_4\)** among all 7,315 quadruples \(a<b<c<d\), checking exactly \(ad,bd,bc\). This colouring refutes forcing at 22, not Conjecture 4.13.
