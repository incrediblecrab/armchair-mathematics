{
  "action": "deepen",
  "reason": "The evidence favors the inequality but does not prove it: the Tits action attains 89/325, and the next recorded value is 2/7. One useful final test is the stabilizer of an unordered pair of orthogonal summands. An element can interchange the summands without fixing either, so this action can have fewer derangements than the corresponding subspace action.",
  "hypothesis": {
    "idea": "Test PSU₆(2) on nondegenerate 2-spaces and on unordered orthogonal decompositions of type 3+3, then extend the same computation through dimension 18.",
    "why": "Both stabilizer fusions can be computed exactly from smaller unitary conjugacy classes. Unlike the isotropic-space test, this detects invariant nondegenerate summands and accounts for elements that swap equal halves.",
    "compute": "Write Uₙ=Uₙ(2). For each k≤n/2, mark the Uₙ-class of diag(a,b) for every pair of class representatives from Uₖ and Uₙ₋ₖ. These are exactly the classes fixing a nondegenerate k-space. For the unordered action with n=2k, additionally mark the classes of [[0,h],[I,0]] for h ranging over Uₖ-class representatives: every element swapping the halves is conjugate to one of these. Identify classes by elementary divisors. For each action sum 3/|C_Uₙ(g)| over unmarked determinant-one classes; this gives the exact PSU proportion because SUₙ has index 3 and central scalars fix the objects. Check that the unrestricted determinant-one mass is 1, then compare each sum exactly with 89/325."
  }
}
