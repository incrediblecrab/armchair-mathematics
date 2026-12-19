{
  "action": "deepen",
  "reason": "Test gluing along four hyperplanes rather than one. A shared rank-two flat has eight sectors, so two seeds can each have a good base without having compatible base choices after a twist. The singleton-gluing result does not settle this case.",
  "hypothesis": {
    "idea": "Let C={x,y,x−y,x+y}. Take two 12-hyperplane F₄ subsets S,T containing C, each with a nice partition in which C is the union of two whole blocks. In dimension six form S(u,v) ∪ T(gu,w), where u=(x,y), v,w are private coordinate pairs, and g ranges over the projective symmetries of C. Test mixed seeds as well as twisted copies of one seed.",
    "why": "The shared blocks can use the same singleton in C: changing that singleton preserves independence because every shared transversal spans the same plane, and the rank-two partition supplies a singleton on every nonempty localization within C. Prioritize seeds for which adjoining neither private block to C gives a rank-three span, to avoid simply stacking rank-one extensions.",
    "compute": "Fix C in the standard F₄ normals and enumerate the 8-element additions from the remaining 20 normals, reducing by symmetries preserving C. Project each seed chamber onto the shared plane. Two chamber masks glue exactly when their open angular intervals overlap after twisting: positive rescaling then gives representatives with identical u. Use these masks to test every base up to antipodes against the six-block product, counting the shared blocks once. For every polynomial match test all joins by upper-bound intersection. Certify any survivor with explicit normals, transversal ranks, singleton checks on all flats, and a histogram mismatch or failed join for every base."
  }
}
