{
  "action": "deepen",
  "reason": "The last round tested construction families but left the unrestricted k=3, n=13 case untouched. Its sparse X→Y interface gives a small symmetry reduction without imposing a construction.",
  "hypothesis": {
    "idea": "A 13-vertex minimally strongly 3-connected digraph with no (3,3) vertex exists in one of the three surviving degree splits.",
    "why": "Write z=13−|X|−|Y| and t=|A(X,Y)|. Up to reversal, the reported bounds leave (|X|,|Y|,z;t)=(5,8,0;3), (6,7,0;3 or 4), or (6,6,1;2). The X→Y arcs contain a matching of size at least 3−z: a smaller vertex cover, together with the z vertices outside X∪Y, would separate the surviving X from Y.",
    "compute": "Enumerate only the X→Y patterns up to permutations within X and Y, then solve each completion by SAT with all other arcs free. Enforce the exact degree classes. For each present heavy arc u→v require a partition L,S,R with u∈L, v∈R, |S|=2 and no other L→R arc. For each failed connectivity check on D−S, add a clause requiring an arc across the failed cut and solve again. For a solution, output adjacency masks, degree pairs, all 92 deletion-set checks and one criticality witness per heavy arc. For an exclusion, retain the pattern list and a checked UNSAT proof per pattern; distinguish timeouts from exclusions."
  }
}
