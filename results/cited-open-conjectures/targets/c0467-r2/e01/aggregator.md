[
  {
    "idea": "False: take the 14-dimensional free join P=Q*Δ for G=S₃×C₅. Let u=(1,1,1) and Q=conv{(0,1), (−eᵢ,−1), (u−eᵢ,−1): 1≤i≤3} in ℤ³×ℤ. Let Δ=conv{e₁,…,e₁₀} in L=ℤ¹⁰+{(a,−a)/3: a∈ℤ⁵, Σaᵢ≡0 mod 3}, with coordinate-sum height. S₃ permutes the three coordinates of Q; odd permutations also swap the two blocks of Δ. A generator z of C₅ rotates both blocks and fixes Q. All free joins below use direct sums of homogeneous lattices and add their heights.",
    "why": "The certificate needs neither a subgroup search nor a large dilation. At (s,z) only the zero simplex box point is fixed, so the volume traces on the three S₃ classes are (18,12,6). If the volume came from a G-set X, these would be the character of Xᶻ: the orders of s and z are coprime. Its sign multiplicity would be (18−3·12+2·6)/6=−1.",
    "compute": "Write ε=sign and V=standard. The numerator of Q is q=A−t²ε+CV, where A=1+2t+5t²+2t³+t⁴ and C=t+2t²+t³. One direct fixed-count check is q(s)=(1−t)[1+2t+4t²+2t³+(1+2t+2t²+t³)Σℓt^ℓ/(1−t^ℓ)], summing over cycle lengths ℓ of s. This follows by writing x=bu−a, w=k−2Σaᵢ, with aᵢ≥0 and 0≤b≤Σaᵢ≤k: integrality forces b and all aᵢ to have the same fractional part r/6, 0≤r<6. For Δ, taking coordinatewise fractional parts leaves box points indexed by zero-sum vectors in (ℤ/3)⁵, graded by their number of nonzero entries. The integral parts cancel the simplex determinant.",
    "progress_signal": "The nonzero box points form free orbits under G/A₃≅C₁₀: neither negation nor a nontrivial rotation fixes one. In weights 2,3,4,5 their counts are 20,20,30,10. Thus φ_P=q[1+U(2t²+2t³+3t⁴+t⁵)], where U is the inflated regular C₁₀ character. Every coefficient of qU=Ind_A₃^G Res_A₃ q is effective, since ε restricts trivially to A₃. The sole deficit in q, one ε in degree two, is covered by 2U in that degree. This certifies both requirements at the explicit parameter 3."
  },
  {
    "idea": "Take the fivefold free join of Q itself, with diagonal S₃ action and C₅ cycling the five summands. This gives a 24-dimensional counterexample without an auxiliary simplex or lattice.",
    "why": "This has the simplest geometry. Effectiveness reduces to six ordinary polynomial calculations, and the same fixed-set sign multiplicity −1 rules out a permutation volume.",
    "compute": "In S₃ class order identity, transposition, 3-cycle, let F=(1+4t+8t²+4t³+t⁴, 1+2t+6t²+2t³+t⁴, 1+t+2t²+t³+t⁴). At (s,1) the numerator is F_s(t)⁵. At (s,zʲ), 1≤j≤4, one block determines the fixed tuple, its height is multiplied by five, and the determinant is det(I−t⁵ρ_Q(s⁵)); hence the numerator is F_s(t⁵). Apply D(x,y,w)=((x+3y+2w)/6,(x−3y+2w)/6,(x−w)/3) to these class triples.",
    "progress_signal": "Set U=D(F⁵), W=D(F(t⁵)), taking powers entrywise. Across degrees 0–20 the coefficient minima of the three entries of (U+4W)/5 are (1,0,0); those of (U−W)/5 are (0,0,0). These account for every irreducible, and higher coefficients vanish. At (s,z), evaluation at one gives (18,12,6)."
  },
  {
    "idea": "Join Q to the coordinate simplex on two p-blocks in the half-integral lattice with integral sum separately in each block. Let C_p rotate both blocks and odd permutations swap them. The separate-block parity construction works for every prime p≥5; p=5 gives dimension 14.",
    "why": "The half-integral simplex and the join of two simplices with rays 2eᵢ are the same construction after rescaling. It gives a uniform proof using only even-subset counts. Only the empty box is rotation-fixed, preserving the obstruction −1.",
    "compute": "Put E=Σᵢ binom(p,2i)tⁱ. The graded character on pairs of even subsets is 1+Reg(C_p)(U+Wε), where U=(E²+E(t²)−2)/(2p) and W=(E²−E(t²))/(2p). Multiply by q. The three multiplicities attached to the regular factor are AU−t²W, AW−t²U and C(U+W).",
    "progress_signal": "Coefficientwise W≤U≤2W: whenever a positive-degree diagonal layer has b=binom(p,2i) members, the corresponding pair layer has at least b² members and b≥p. All three multiplicities are therefore nonnegative, and 2[t]W=p−1 covers the degree-two deficit in q. At p=5 the final ε⊗1 multiplicity in degree two is 13. The same repair also works without Q: the free join of Δ₂×[0,1], [0,2] and conv{(1,0),(0,1),(−1,−1)} has the same formula for q with A replaced by 1+2t+3t²+3t³+2t⁴, and the same volume traces."
  },
  {
    "idea": "An independent counterexample avoiding Q uses D×C₃, where D is dihedral of order 10. Let A be the disjoint union of the regular D-set and the regular C₂×C₃-set, inflated through the respective quotients. Join Δ_A×[0,1] to three trivial-action copies of T=conv{e₁,…,e₂₉,−Σeᵢ}.",
    "why": "This tests the conjecture with a different group and a different source of the obstruction. For a generator z of C₃, the cycle counts of (d,z) on A are 12 at the identity, 6 at reflections and 4 at nonidentity rotations. The putative z-fixed set has reflection-sign multiplicity 30³(12−5·6+4·4)/10=−5400.",
    "compute": "Let U=1+t+⋯+t²⁹=h*_T. If S=∏cycles(1−t^ℓ)⁻¹, the prism series is S+tS′. Multiplication by its determinant and one copy of U gives B=1+Σ_{k=1}^{29}|Fix_A(gᵏ)|tᵏ+15t³⁰. Thus φ=U²B and φ(1) is 30³ times the cycle count. Only the inflated reflection-sign character can have negative multiplicity in B: the abelian summand stays a permutation character under the power map, and the regular D summand is checked on its three element orders.",
    "progress_signal": "The sign multiplicities b₀,…,b₁₅ in B are (0,2,−4,4,−4,6,−4,2,−4,4,0,2,−4,2,−4,8), with b₃₀₋ₖ=bₖ. The minimum over 0≤i≤88 of Σₖ bₖ max(0,30−|i−k−29|) is zero. This certifies effectiveness in dimension 106; one or two copies of T would not suffice."
  },
  {
    "idea": "Use the ordinary doubled simplex instead: join Q to conv{2e₁,…,2e₂ₚ} in the integral lattice with even total sum and height Σxᵢ/2. Keep the two-block action. This gives a 14-dimensional example at p=5.",
    "why": "Unlike separate-block parity, total parity admits the full set as well as the empty set on the z-fixed box. The fixed-set traces become (36,24,12), so the forbidden sign multiplicity is −2.",
    "compute": "The box consists of all even subsets, graded by half-size. In any C_p isotype, its trivial and sign multiplicities in degree 1≤i<p are aᵢ,bᵢ=(binom(2p,2i)±binom(p,i))/(2p), respectively. Degrees 0 and p each add one trivial character only in the trivial C_p isotype. The join multiplicities are Aa−t²b, Ab−t²a and C(a+b).",
    "progress_signal": "For the interior layers, aᵢ≥bᵢ and 5bᵢ≥aᵢ by binom(2p,2i)≥binom(p,i)². The two endpoint subtractions in the sign polynomial are covered by b₁=bₚ₋₁=p−1 through the terms 2tb and 2t³b. This proves effectiveness for every prime p≥5."
  },
  {
    "idea": "Join Q to a six-row code simplex. Index coordinates by S₃×C_p with the translation action; require binary words to be even in each row and even separately on each A₃-coset in each column. Use the coordinate simplex in ℤ⁶ᵖ+½C_code.",
    "why": "This merges the open-cone, closed-cone and transposed-array proposals. No weight enumerator is needed: the stabilizers themselves certify effectiveness. At p=5 the dimension is 34.",
    "compute": "A codeword with stabilizer H contributes t^(wt/2) Ind_H^G Res_H q. A nonzero word cannot be fixed by a nontrivial column shift, since constant rows of odd length have wrong parity. Nor can a 3-cycle fix it, since a constant even triple is zero. Coprimality therefore gives |H|≤2. The only problematic coefficient of q restricts to 7·1+sign on a transposition subgroup.",
    "progress_signal": "The weight-four rectangle on rows {1,(123)} and columns {0,1} has trivial stabilizer. Its regular orbit in degree two supplies the missing ε from the zero word. Only zero survives on the z-fixed box, giving the obstruction −1 for every prime p≥5."
  },
  {
    "idea": "Join Q to three five-coordinate simplex blocks, with S₃ permuting rows and C₅ rotating columns. Use half-integral coordinates with integral row sums. This merges the three-row code, doubled-simplex and repeated-triple proposals at their common 19-dimensional witness.",
    "why": "The entire calculation uses one row polynomial H=1+10t+5t². Additional triples multiply an already effective numerator by a graded permutation character, so they need no new search.",
    "compute": "The row-triple traces at trivial C₅ coordinate are B=(H³,H(t)H(t²),H(t³)); at every nontrivial C₅ coordinate they are 1. Set J_s=F_s(B_s−1)/5 using the Q class polynomials F above. The nontrivial C₅ isotypes have S₃ character J; the trivial isotype has J+q.",
    "progress_signal": "The sign multiplicities of J in degrees 0–10 are (0,0,11,75,278,546,642,415,156,32,2). Its trivial multiplicities are nonnegative, and its standard multiplicities are nonnegative because J_e≥J_(123) coefficientwise. The 11 copies in degree two cover q's single deficit, while the z-fixed-set sign multiplicity remains −1."
  },
  {
    "idea": "Join Q to five cyclically permuted copies of the polygon R=conv{(0,0),(5,−1),(6,−1),(6,1),(5,1)}. Odd permutations reflect R across y=0. This gives a 19-dimensional witness with no parity lattice.",
    "why": "The polygon and its fixed interval give volume traces 14 and 12. The resulting mixed traces (252,144,84) have sign multiplicity −2. The effectiveness check has degree only 14.",
    "compute": "The polygon numerator is H+tε with H=1+7t+5t². Put E=((H+t)⁵+(H−t)⁵)/2 and O=((H+t)⁵−(H−t)⁵)/2. For d=4,−1 set a=(E+dH(t⁵))/5 and b=(O+dt⁵)/5. The three multiplicity polynomials are Aa−t²b, Ab−t²a and C(a+b).",
    "progress_signal": "Their coefficient absolute sums are (836536,239224,430304) for d=4 and (836394,239226,430248) for d=−1. Each equals the corresponding evaluation at one, certifying that no coefficient is negative."
  },
  {
    "idea": "For a Cartesian-product witness, take Q×mR in dimension 52 with G=S₃×C₃₅. In the tensor product of the sum-zero lattices on 3, 5 and 7 letters, take R to be twice the convex hull of all tensors of three roots eᵢ−eⱼ, one from each factor. Use the natural S₃ action and simultaneous 5- and 7-cycles. Take m=2¹⁰⁰⁰.",
    "why": "This merges the rank-48 tensor-product padding proposals. At (s,z) all moving eigenvalues have order 35, 70 or 105, so the fixed section is {0} and the moving determinant at one is 1. The mixed traces therefore retain the obstruction −1.",
    "compute": "Only the identity and (transposition,1) have positive-dimensional fixed sections in R, of dimensions 48 and 24. The latter is lattice because projecting a doubled vertex 2v gives v+sv. Multiplying Q's fixed counts by its degree-24 Ehrhart polynomial raises pole orders by at most 24, cleared by (1−t)²⁸(1+t)²⁵. Each irreducible multiplicity in degrees 1–52 is consequently an integer-valued polynomial f(m) of degree at most 48. Only the identity contributes to its top term; its positivity follows by iterating H↦t(1−t)H′+(5+j)tH for j=0,…,47 from H=h*_Q.",
    "progress_signal": "The top Newton difference is at least 1. At the 49 interpolation points, |f(m)|≤2⁵⁴·105⁴·10193⁴⁸<2⁷⁵⁴, so lower differences have magnitude below 2⁸¹⁰. At the stated m, binom(m−1,48)>48·2⁸¹⁰ binom(m−1,47). This proves effectiveness without enumerating the dilated polytope."
  },
  {
    "idea": "A free-sum alternative is Q⊕(mB)³ in dimension 76. In (ℤ⁵/ℤ1)⊗(ℤ⁷/ℤ1), let B be the hull of the 35 tensors of standard generator classes. C₃₅ shifts both indices and S₃ permutes the three copies. Take m=5256·10²⁰.",
    "why": "This uses identity-trace domination rather than interpolation. Q has integral gauge, so fixed lattice-point counts give multiplication of the free-sum numerators. On a cycle of length ℓ of s, the moving determinant at (s,z) contributes det(I−z^ℓ)=Φ₃₅(1)=1, preserving the obstruction −1.",
    "compute": "With L(k)=|kB∩Λ|, the padding numerator at (s,1) is (1−t)∏ℓ(1−t^ℓ)²⁴ ΣₖL(mk)^(number of cycles)tᵏ. At (s,zʲ), j≠0 mod 35, it is ∏ℓ det(I−t^ℓ z^(jℓ)). Products are over the cycles of s.",
    "progress_signal": "Put a=10²⁰. Since B³ contains the standard 72-simplex, its dilation gives identity coefficients at least a⁷² in degrees 1–72: in the simplex box choose the first 72 residues in [im/73,im/73+a) and complete their sum to im. Convolution with h*_Q extends the bound through degree 76. Each nonidentity trace coefficient is bounded by 18·2⁷³(153m)⁴⁸, and 209 times this bound is less than a⁷². Every irreducible inner product is therefore positive in those degrees."
  },
  {
    "idea": "Unconfirmed search: weighted S₆ crown polytopes conv{(aeᵢ,beⱼ,1): i≠j}, with positive integers a,b. Test permutation feasibility before computing the numerator.",
    "why": "There are only eleven conjugacy-class traces, and one fixed orbit matrix serves every parameter. Unlike the preceding entries, no infeasible parameter is certified.",
    "compute": "For r cycles of lengths ℓⱼ, f fixed letters and h=gcd(ℓⱼ), test the volume trace (binom(2r−2,r−1)−f)(ab)^(r−1)h·gcd(h,a,b) against nonnegative integer combinations of the S₆/H characters. For a failed parameter count nonnegative uⱼ,vⱼ with Σℓⱼuⱼ=ak, Σℓⱼvⱼ=bk and buⱼ+avⱼ≤abk. Use 2r−1 samples per residue modulo lcm(ℓⱼ), then multiply the exact series by ∏ⱼ(1−t^ℓⱼ)²/(1−t).",
    "progress_signal": "Retain a parameter only with both an integer orbit-feasibility obstruction and a polynomial numerator having nonnegative S₆ irreducible multiplicities in every degree."
  },
  {
    "idea": "Unconfirmed search: signed affine root polytopes for G=AGL(1,p²)×C₂. Start at p=3. In the sum-zero lattice on p² coordinates, take Σ|xᵢ|≤2m, with affine coordinate permutations and central negation z.",
    "why": "The traces and fixed counts are exact, but the subgroup feasibility problem is more involved and no counterexample parameter is known from the proposals.",
    "compute": "Write an affine permutation π in cycle type 1ᶠdᵇ, representing the identity by f=0,d=1,b=p², and put j=f+b−1. Test V(π)=d^(1−f)binom(2j,j)mʲ and V(zπ)=2ʲ for odd d or (4m)ᵇ for even d against the integer orbit matrix. To check a surviving parameter, count fixed lattice vectors of norm at most 2mk: coordinates are constant on unsigned cycles and alternate on signed cycles, vanishing on signed odd cycles. Multiply each exact count series by its homogeneous determinant and take character inner products.",
    "progress_signal": "An orbit-matrix failure is a useful first filter, not a counterexample by itself. Require the exact coefficientwise effectiveness certificate at the same p,m."
  }
]
