[
  {
    "idea": "Test the first possible counterexample, at modulus 64. Its odd part has only 32 possible masks after an odd dilation.",
    "why": "64 is the first power of two for which the open odd-density window contains an integer count. A witness must have 21 odds and 20 evens. Some even x must have both x and 2x in A: otherwise the layer inequalities in Proposition 2's proof give |A| ≤ 40. The odds therefore contain no triple z,z+x,z+2x. If 4 divides x, counting those triples separately in each odd class modulo 4 allows at most 10 odds per class, contradicting 21. Thus an odd dilation normalizes x to 2.",
    "compute": "Write the odds as 2j+1 with j modulo 32. The 11 missing indices have cyclic gaps at most 3 summing to 32, so they are exactly {s+3i mod 32 : 0 ≤ i ≤ 10}. Try all 32 phases s. Force 2 and 4 into A and solve for 20 evens, forbidding every cube from x ≤ y ≤ z, including repetitions.",
    "progress_signal": "A feasible phase gives a 41-residue witness; 32 infeasible phases exclude modulus 64 outright. For this and the other searches, print the residue list and independently compute C(A) = Σ |A ∩ (A−x) ∩ (A−y) ∩ (A−x−y)| over ordered x,y in A with x+y in A, modulo the stated order. C(A)=0 is the exact cube-free certificate."
  },
  {
    "idea": "At modulus 256, look for a sign-symmetric set whose odd part repeats after 128 but whose even part can break that period.",
    "why": "This retains an admissible odd density without making A a quotient pullback. The odd orbits {r,−r,r+128,−r+128} have size four, so 84 is the only odd count in the minimal-counterexample window. The even part needs at least 77 residues and is constrained only by sign symmetry.",
    "compute": "Use 32 odd-orbit bits and 64 free even-orbit bits, excluding 0. Select exactly 21 odd orbits and impose the cube clauses on orbit bits. Split on the necessary even doubling pair x,2x: odd dilation preserves both symmetries, and only x=2 or x=4 need be tried. Indeed, the projected odd mask has 42 of 64 indices; if 8 divides x, the forbidden step-x/2 triples allow at most 10 indices in each of four classes modulo 4.",
    "progress_signal": "An even completion of size at least 77 gives at least 161 residues to certify. Infeasibility in both normalized branches excludes this symmetry class at order 256, not asymmetric sets."
  },
  {
    "idea": "At modulus 128, test a lift that meets every antipodal pair {r,r+64} and takes both members of exactly 17 pairs.",
    "why": "This gives 81 residues without requiring any symmetry. Since 0 is forbidden, 64 is selected. The set F of doubled fiber indices must be sum-free modulo 64: full fibers at r,s,r+s would give a cube with third generator 64. The odd-density window requires exactly 9 or 10 odd indices in F.",
    "compute": "Run one SAT instance for each odd count in F. Require every fiber nonempty, exactly 17 full, and impose the sum-free clauses on F and the original cube clauses modulo 128. Add the pruning implication r in F ⇒ 2r not in A: both lifts of r are selected, and their triples cover both lifts of 3r, at least one of which is selected. Hence selecting 2r would complete a repeated-generator cube.",
    "progress_signal": "A solution directly specifies the 17 full fibers and the chosen lift in each of the other 47, an explicit 81-residue object. Two infeasibility results exclude the no-empty-fiber construction in the required odd window."
  }
]
