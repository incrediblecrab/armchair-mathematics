{
  "action": "deepen",
  "reason": "The adjacent and opposite pair tests cannot see terms that require three or four class sizes to grow together. The full four-parameter family is within reach: dihedral symmetry reduces its interpolation grid from 256 points to 55.",
  "hypothesis": {
    "idea": "Unequal growth of all four classes in the rank-nine transversal cycle could produce a nonreal gamma root even though every tested two-parameter slice is real-rooted.",
    "why": "A proper flat contains at most three elements of a class unless it contains the whole class. Along a flag, the partial subsets are nested, so their largest member accounts for all choices from that class before it becomes full. Thus the gamma quartic has binomial degree at most three in each class size.",
    "compute": "Recover every mixed binomial coefficient polynomial Q from the grid {4,5,6,7}^4 by exact kernel inversion and finite differences. Test the signs of Q(0), −Q(−1/16), Q(−1/3), −Q(−1), and [z^4]Q. Nonnegativity throughout, with strict signs for Q indexed by (0,0,0,0), certifies four negative roots for every class-size tuple ≥4. If that test fails, prioritize integer tuples whose growth rates make the offending mixed terms dominant. Report a counterexample only after direct defining-kernel recomputation at an explicit tuple and an exact Sturm count showing nonreal roots."
  }
}
