REPORT:

**Neither prescribed family gives a counterexample for \(k=3\).** In the 16-vertex family, every minimally strongly 3-connected contraction has at least **eight** vertices of indegree and outdegree 3. In the 18-vertex family, avoiding all such vertices as prescribed leaves at least **four individually removable arcs**.

The exact test was independent of the contraction: a nonmatching edge \(e=lr\) is critical precisely when some tight \(U\) has \(l\) as the unique neighbor of \(r\) in \(U\). Deleting \(e\) then leaves \(|N_{B-e}(U)|=|U|+2\). The matching still covers \(U\), so \(M^{-1}(N_{B-e}(U))\setminus U\) has exactly **two** vertices; deleting them blocks \(l\) from reaching \(M^{-1}(r)\).

**16-vertex cells.** The matched port counts must be \((q+1,q,q)\), for \(q=0,1,2,3\). In **each** case, seven simultaneous \((3,3)\) vertices or fewer was UNSAT under minimality, and eight was attained. One attaining digraph has successor bitmasks, indexed from zero,
`[38,1048,146,262,42,28,8960,33089,5632,1217,705,12296,51204,51232,14336,28672]`.
It passed all 137 vertex-deletion sets; deleting any single arc made at least one set fail. Its \((3,3)\) vertices are exactly \(\{0,4,5,6,8,11,14,15\}\).

**18-vertex squares.** Each component leaves nine nonmatching high–high edges. Requiring any eight of them to be critical was UNSAT: the 36 choices of matched and omitted edges reduce to 19 symmetry representatives, all refuted with 302,546 checked RUP additions in total. Thus at least two arcs per component are removable. This is a lower bound, not a claim that four is attainable. All 1,225 expanding random samples had all 18 heavy arcs removable. A targeted completion passed all 172 deletion sets with no \((3,3)\) vertex and exactly two critical heavy arcs: its tight-set certificates \((\text{arc},U,S)\), with sets given as bitmasks, were \((10\to0,8130,32784)\) and \((15\to4,253965,1056)\). The other 16 heavy arcs were removable.

These exclusions settle the proposed search families, not the general \(k\ge3\) question.
