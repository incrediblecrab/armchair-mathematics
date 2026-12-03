{
  "action": "deepen",
  "reason": "The reported rank tests require all parallel base chords to stay parallel. A counterexample can have a nongeneric planar projection in which several distinct spatial directions appear parallel. On a circle, the weaker requirement is exact and testable: the chords need only pair off within each base direction.",
  "hypothesis": {
    "idea": "Search non-affine singleton lifts of the regular 31-gon on indices I={0}∪{nonzero quadratic residues mod 31}, then the analogous 47-gon. For p=31 each nonempty index-sum class has four chords, giving just three possible pairings per class.",
    "why": "Write z_i=exp(2πi·i/p), with the first i in the exponent denoting the imaginary unit. Within one index-sum class, two lifted chords are parallel exactly when their slopes b_ij=(h_j−h_i)/(z_j−z_i) agree. The chords in that class are disjoint, so a slope occurring k times gives m=|I|−k at a generic perpendicular normal. Thus every slope must have even multiplicity, but the slopes need not all agree.",
    "compute": "Pin h_0=h_1=h_2=0 by subtracting an affine height. First reduce the slope coefficients at a primitive p-th root in characteristic two. For each chord class form the single row Σ b_ij: modulo two this row lies in the span of the equal-slope equations of every possible pairing. Full rank on the |I|−3 free columns therefore excludes all pairings at once; record a nonzero minor. If deficient, branch on pairings, pruning full-rank branches and solving survivors exactly over the cyclotomic field. For each nonzero surviving height space, test the cross-product normals, including exceptional subspaces where additional determinants vanish. Report a counterexample only with explicit heights and the complete exact projection counts."
  }
}
