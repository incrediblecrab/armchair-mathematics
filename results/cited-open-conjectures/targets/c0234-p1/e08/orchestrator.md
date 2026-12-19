{
  "action": "deepen",
  "reason": "The repeated-root search can fail identically in a characteristic even when legal halves exist. Letting the roots of A vary could instead give an explicit field-size cutoff for every odd half-length, narrowing where a counterexample can occur.",
  "hypothesis": {
    "idea": "For n=2m+1, construct legal halves from m points on the curve u(u−1)=tⁿ. This curve works in characteristic two as well as odd characteristic.",
    "why": "Choose points with distinct nonzero tᵢ. Set A(Y)=∏(1−tᵢY) and interpolate deg c<m by c(1/tᵢ)=uᵢ/tᵢᵐ. Then A divides 1+Yc(Yᵐ−c) exactly, since that polynomial vanishes at every 1/tᵢ. Taking B/X=Yᵐ−c and C/X=c gives B+C=Xⁿ; only legality of the peel remains.",
    "compute": "First prove the peel determinants are not identically zero in any characteristic: specialize tᵢ=sxᵢ on the branch uᵢ→0 and rescale Z=sY. The limiting peel pair is (∏(1−xᵢZ), Zᵐ); check its successive degree drops via determinant minors with a unique monomial of coefficient ±1. Then bound the excluded point tuples by degree and use the Weil bound to obtain an explicit q cutoff. Work out n=17 first and verify a resulting word directly with (1). Failure on this curve is not a counterexample."
  }
}
