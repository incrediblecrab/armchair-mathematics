{
  "action": "team",
  "reason": "At height 8 the marked-triple search is complete. Its complement splits exactly according to whether the heavy flats contain a spanning pair. At height 9, tight anchor inequalities give a separate test that does not require enumerating arbitrary height profiles.",
  "hypothesis": {
    "idea": "Test three slices on the freely extended Fano dual: the two remaining positive-line support types at a=8, and the zero-line marked-triple slice at a=9. Call a rank-three flat heavy if its height is at least 3.",
    "why": "At a=8, if heavy flats R,S span but there is no spanning triangle, every other heavy flat must share a hyperplane with R or S. If no heavy pair spans, the heavy support lies in a clique of the graph joining nonspanning pairs. At a=9 with zero line heights, a spanning heavy triple exhausts each anchor’s mass budget: its heights are (3,3,3), the anchor height is zero, and each of the three join blocks must receive exactly 3.",
    "compute": "1. At a=8 fix a spanning heavy pair up to symmetry, cap heights outside its two hyperplane neighborhoods at 2, and forbid all heavy spanning triangles. 2. At a=8 enumerate maximal nonspanning cliques up to symmetry; cap heights outside each clique at 2 without requiring every member to be heavy. In both searches retain positive line heights as variables and impose the 952 curve cuts. 3. At a=9 fix a spanning triple up to symmetry and impose every anchor equality before branching on hyperplane heights. For any Q<0 survivor, require exact V>0, witnesses on every strict interval, and an independent LLPP Euler calculation. Report unfinished branches separately from exclusions."
  }
}
