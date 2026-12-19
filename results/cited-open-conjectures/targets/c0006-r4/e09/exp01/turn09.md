REPORT:

**\(R_{\mathrm{ord}}(\mathrm{MC}_6,\mathrm{AP}_6)=28\).** The degree-20 neighbourhood search excluded every colouring on 28 vertices, and the 27-vertex witness passed exact verification. Thus \((6,6)\) agrees with Conjecture 4.13; it is not a counterexample. The general conjecture remains unresolved.

**Upper bound.** Avoidance permits at most \(27+26+25+24=102\) blue edges: a blue edge’s longest left-first alternating traversal has length \(r\le4\), and two edges of the same length label cannot share their terminal endpoint, since the farther traversal would extend along the nearer edge. Hence there are at least 276 red edges. In any vertex’s cyclically ordered red neighbourhood, five vertices on an increasing red path would close a red \(\mathrm{MC}_6\) through that vertex. The resulting four path-rank classes are blue cliques of size at most five, so red degree is at most 20. The total deficit from 20 is therefore at most eight, placing the first degree-20 vertex in positions 1–9.

The search tested all **1,662,804** rank words at all nine splits. Testing forced blue edges in the **original linear order** left **845** word/split pairs across **285** words. For \(t=0,\ldots,8\) neighbours before the anchor, the survivor counts were \(125,75,75,125,75,35,45,90,200\). A second traversal computation reproduced the same survivor table. Exact SAT search covered every surviving profile and placement, without fixing any edge from the 27-vertex witness. All nine anchor-position cases were UNSAT; independent unit-propagation checking reached contradiction in each, with **2,059,359 checked RUP additions** in total.

**Lower certificate.** On \([27]\), index unordered pairs lexicographically starting at bit 0, and colour a pair red exactly when its bit is set in this hexadecimal integer:
```text
154e3c507c7f0fc1fe1ff0ffc3ff87ff87ffc3fff8fffc1fffe1ffff05ffffd7ffff7fffe82ffffe3ffff40
```
It has 254 red edges. Over all **296,010** increasing tuples \(a<b<c<d<e<f\), exactly **zero** had all of \(ab,bc,cd,de,ef,af\) red, and exactly **zero** had all of \(af,bf,be,ce,cd\) blue.
