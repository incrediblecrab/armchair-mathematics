[
  {
    "idea": "False. A 10-dimensional counterexample is the free join J = S * ([-1,1] × B) for G = S₃ × C₅. In Z⁴ take S = conv{(0₃,1), (−eᵢ,−1), (u−eᵢ,−1) : 1≤i≤3}, where u=(1,1,1). Take B = conv{ē₁,…,ē₅} in Z⁵/Z(1,1,1,1,1). S₃ permutes the first three coordinates of S and acts by sign on the interval; a generator z of C₅ cycles the coordinates of B. Embed the two homogenized factors in separate lattice summands and add their heights.",
    "why": "The volume character on (s,z), for s the identity, a transposition and a 3-cycle, is (180,120,60). If the volume came from a G-set X, these would be the character values of S₃ on Xᶻ: the coprime orders imply Fix(s,z) = Fix(s,1) ∩ Fix(1,z). Its sign multiplicity would be (180−3·120+2·60)/6 = −10.",
    "compute": "Write ε,V for sign and standard. The seed numerator is q=A−εt²+VW, where A=1+2t+5t²+2t³+t⁴ and W=t+2t²+t³. One direct fixed-count check: for cycle lengths ℓ of s, put cⱼ=[vʲ](1−v³)/∏(1−v^ℓ). Grouping lattice points (x,w) of kS by j=Σᵢ(max x−xᵢ) and a=k−w−2j gives Nₛ(k)=Σ_{j=0}^k cⱼ Σ_{a=0}^{2(k−j)}(j+1+⌊a/3⌋+⌊a/6⌋). Multiplying its series by (1−t)²∏(1−t^ℓ) gives q. For B the five simplex box points have one point in each degree 0,…,4, so put H=1+t+t²+t³+t⁴, F=H−1 and C=(1+t)H. Multiplying the fixed counts of B by the interval counts (2k+1 or 1) gives prism numerator C+F(1+ε)Reg(C₅). The join cone is a product, so its numerator is q times this polynomial.",
    "progress_signal": "Complete certificate. Since (1+ε)q=(A−t²)(1+ε)+2VW, the only multiplicity needing cancellation is sign tensored with trivial C₅. It equals (A−t²)F−t²C = t+2t²+5t³+7t⁴+7t⁵+5t⁶+2t⁷+t⁸. Thus every coefficient is effective. At (s,z) the regular term vanishes and C(1)=10 multiplies the seed traces (18,12,6), giving the obstruction above."
  },
  {
    "idea": "A 14-dimensional certificate using only small orbit counts: join S to the simplex on ten unit vectors in L=Z¹⁰+{(a,−a)/3 : a∈Z⁵, Σaᵢ≡0 mod 3}, with coordinate-sum height. The generator z cycles the five positions; odd permutations in S₃ exchange the two rows.",
    "why": "The simplex box consists of ternary length-five words of sum zero, graded by support size. Only the zero word is z-fixed. Every other word has a free orbit under the quotient C₂ × C₅ acting by negation and rotation.",
    "compute": "Counting by support gives box numerator 1+R(2t²+2t³+3t⁴+t⁵), where R is the regular C₂ × C₅ character inflated to G. Multiply by the seed q above. For each coefficient U of q, R⊗U is induced from its restriction to A₃ × {1}; that restriction is effective, including for q₂, whose A₃ multiplicities are (4,2,2).",
    "progress_signal": "The only deficit from the zero word is −ε in degree two, and 2R in that degree supplies two copies. The forced character on Xᶻ is (18,12,6), with sign multiplicity −1. The same proof works with modulus m≥3 coprime to 10; m=3 suffices."
  },
  {
    "idea": "Merge the cyclic-join proposals into one independent certificate: take five copies of the homogenized S in (Z⁵)⁵, take their free join, rotate the summands by C₅ and act diagonally by S₃. The dimension is 24.",
    "why": "This uses no auxiliary lattice or simplex. At (s,1) the five cone coordinates are independent. At (s,zʲ), j≠0, one coordinate fixed by s⁵ determines the tuple, with height multiplied by five. The block determinant is likewise det(I−t⁵s⁵), and s⁵ is conjugate to s.",
    "compute": "In S₃ class order let F be the three seed polynomials with coefficient rows (1,4,8,4,1), (1,2,6,2,1), (1,1,2,1,1). Put D(x,y,w)=((x+3y+2w)/6,(x−3y+2w)/6,(x−w)/3), U=D(F₁⁵,F₂⁵,F₃⁵), and T=D(F₁(t⁵),F₂(t⁵),F₃(t⁵)). The multiplicity triples are (U+4T)/5 for trivial C₅ and (U−T)/5 for each nontrivial C₅ character.",
    "progress_signal": "For both triples the componentwise minima in degrees 2,…,18 are (15,1,12); degrees 1 and 19 give (2,0,1); degrees 0 and 20 contain only the trivial G-character, once. At (s,z) the traces are again (18,12,6), forcing sign multiplicity −1 on Xᶻ. No larger prime is needed."
  },
  {
    "idea": "Merge the binary two-row simplex joins. The ordinary dilated-simplex version joins S to conv{2e₁,…,2e₁₀} in the even-sum lattice, with height half the coordinate sum. Rotate two rows of five simultaneously and let odd permutations swap rows.",
    "why": "Box points are even subsets graded by half their size. At (s,z) only the empty and full subsets are fixed, so the forced character on Xᶻ is (36,24,12), with sign multiplicity −2.",
    "compute": "At p=5 the box numerator is H+Reg(C₅)[U+(1+ε)D], where H=1+t⁵, U=t+2t²+2t³+t⁴ and D=4t+20t²+20t³+4t⁴. These count the fixed subsets, equal-row rotation orbits, and free swap-and-rotation orbits, respectively. In the product with q the worst sign multiplicity is (A−t²)D−t²(U+H), coefficientwise nonnegative; all other multiplicities are nonnegative directly.",
    "progress_signal": "This gives a 14-dimensional counterexample in a familiar lattice. Requiring even weight in each row instead gives H=1, U=2t²+t⁴ and D=2t+10t²+10t³+2t⁴ in the same calculation, with obstruction −1. The iterated-pair proposal adds no new test: further pairs just multiply by the effective box numerator."
  },
  {
    "idea": "Merge the three-row residue-matrix joins. A representative is S joined to the simplex on the fifteen matrix units in the lattice of quarter-integral 3×5 matrices with integral row and column sums. S₃ permutes rows, C₅ cycles columns, and matrix height is the entry sum.",
    "why": "Box points are residue arrays modulo four with zero row and column sums. A z-fixed array is zero since 5 is invertible modulo four. An S₃-fixed array is zero since 3 is invertible. Thus every nonzero array has stabilizer a proper subgroup K of S₃ × {1}.",
    "compute": "An orbit at height j contributes tʲ Ind_K^G Res_K q. The problematic q₂ restricts effectively to every proper subgroup of S₃: its C₂ and C₃ multiplicities are (7,1) and (4,2,2). The array with upper-left block ((1,3),(3,1))/4 and all other entries zero has height two and trivial stabilizer.",
    "progress_signal": "Its regular orbit cancels the zero array's −ε in degree two, while the forced sign multiplicity on Xᶻ remains −1. The row-even binary variant is costlier: nonzero triples of identical rows have stabilizer S₃ and must be paired with free orbits of distinct rows. The modulus-four construction avoids that extra check."
  },
  {
    "idea": "Retain the Cartesian-product construction as a higher-cost counterexample not using a join. Put Uₐ=Zᵃ/Z(1,…,1), W=U₃⊗U₅⊗U₇, and R=2 conv{±ēᵢ⊗ēⱼ⊗ēₖ}. Take S × LR with L=2¹⁰²⁴. S₃ acts on S and U₃; z generates C₃₅ by simultaneous 5- and 7-cycles.",
    "why": "At (s,z) the transverse fixed space is zero and det(I−(s,z)|W)=1: eigenvalue orders are 35, 70 or 105, none a prime power. Thus the same fixed-subset sign obstruction −1 survives independently of L.",
    "compute": "For x=(s,zᵃ), let Eₓ(k) count kRˣ in the fixed lattice. Its degree is 48 at the identity, 24 at (transposition,1), and zero otherwise; doubling makes the transposition-averaged vertices integral. With θ=t d/dt and Dₛ the seed determinant, the numerator is Dₛ det(I−tx|W) Eₓ(Lθ)(q(s)/Dₛ). The transverse determinant cancels the extra derivative poles. In each degree 1,…,52 only the identity supplies the L⁴⁸ term, positively: applying θ to H/(1−t)ᵇ updates numerator coefficients by jHⱼ+(b+1−j)Hⱼ₋₁, starting with H=q(e), b=5.",
    "progress_signal": "For each irreducible multiplicity, samples L=1,…,49 are bounded in absolute value by 2⁵⁴·107⁴·10389⁴⁸<2⁸⁰⁰, using coordinate bounds 1 and 2 for S and R. Lower Newton coefficients are therefore bounded by 2⁸⁴⁸, whereas the leading one is a positive integer. At L=2¹⁰²⁴, binom(L−1,48)>48·2⁸⁴⁸·binom(L−1,47), proving positivity; degree zero is trivial. This certificate is exact but substantially more expensive to audit."
  },
  {
    "idea": "Best remaining exploratory test: the root permutahedron conv{eₓ−eᵧ : x≠y in F_q} in the sum-zero lattice, acted on by AGL(1,q), q=pʰ, h≥2.",
    "why": "Effectiveness is already accounted for: with W the sum-zero representation, the degree-i character is End(∧ⁱW). Only permutation membership remains, and it has a divisor-sized exact test.",
    "compute": "Put Bₙ=binom(2n,n). For identity, nonzero translation, and multiplier orders ℓ>1 the target is (B_{q−1}, pB_{q/p−1}, (B_{(q−1)/ℓ})ℓ). The orbit columns are (q(q−1)/(ud), q(u−1)/(ud), ((q−1)/d·1_{ℓ|d})ℓ), with d|q−1, u=pˢ, 0≤s≤h and ord_d(p)|s, using ord₁(p)=1. Test nonnegative integer membership.",
    "progress_signal": "An infeasibility certificate at a specified q would suffice. The first parameter q=4 passes: two copies each of G/C₃ and G/C₂ realize (20,4,2)."
  },
  {
    "idea": "Search code-glued boxes for C₁₂. Take an order-12 signed permutation A, an invariant binary code C, and P=∏[0,Lᵢ] in Zᵈ+C/2, with lengths constant on cycles. Act about the box center by A.",
    "why": "No subgroup enumeration is needed. If Fⱼ=φ[1](gʲ), the forced number of six-point orbits is (F₆−F₃−F₂+F₁)/6.",
    "compute": "For each power, split signed cycles into positive and negative. At k≡r mod 2 sum ∏_{positive B}(kL_B+1−c_B) over cycle-constant codewords with c_B≡rL_B mod 2 on negative cycles. Multiply the generating series of these two parity polynomials by (1−t)∏_B(1−sign(B)t^|B|). Test every orbit count by divisor Möbius inversion.",
    "progress_signal": "A negative orbit count is a cheap rejection of permutation. To certify a new example, also require exact polynomial cancellation and nonnegative integral degreewise C₁₂ Fourier multiplicities. No failing code is specified."
  },
  {
    "idea": "Merge all even-sum cube searches into P=[−a,a]⁴ˢ in D₄ₛ, with B₄ acting by the same signed permutation on each four-coordinate block. Start with s=1 and even a.",
    "why": "Even a gives an invariant lattice barycentric triangulation, hence effectiveness. The lattice change affects volume traces differently on different classes, so the ordinary cube permutation model does not decide the test.",
    "compute": "Across all blocks let R,B,O count positive cycles, negative cycles, and odd-length positive cycles. The fixed count is ((2ak+1)^R+(−1)^(akO)(2ak+1)^(R−O))/2. The volume is R!(2a)^R·2^B·∏_{positive C}|C| divided by 2 if O>0. Test membership in the nonnegative integer span of the B₄ coset-action characters.",
    "progress_signal": "A failed orbit test at even a suffices. At odd a also check the numerator's irreducible multiplicities through degree 4s: the possible pole at −1 is canceled by the even positive cycles and, when needed, an odd negative cycle. No failing parameter is specified."
  },
  {
    "idea": "Test the S₆-permutahedra conv(S₆·(0,0,0,1,1,s−2)), s≥4, in the lattice with height Σxᵢ/s integral.",
    "why": "Composite cycle types impose simultaneous orbit constraints, but this requires a larger coset-character test and a separate effectiveness check.",
    "compute": "For cycle lengths ℓ₁,…,ℓᵣ use cycle sums yᵢ∈ℓᵢZ, y≥0, Σyᵢ=ks. Impose yᵢ≤k(s−2) on singletons, yᵢ≤k(s−1) on 2-cycles, and yᵢ+yⱼ≤k(s−1) on singleton pairs. With n=lcm(ℓᵢ), the first nr counts recover the fixed Ehrhart quasipolynomial. Multiply its series by ∏ᵢ(1−t^ℓᵢ).",
    "progress_signal": "Require polynomiality and nonnegative irreducible multiplicities, then exact infeasibility of the S₆ coset-character equations at t=1. The 6-cycle trace gcd(s,6) is a useful check, not by itself an obstruction."
  },
  {
    "idea": "Prune two search directions: standalone lattice simplices with vertex-permuting actions, and standard order or chain polytopes with poset-automorphism actions, including rotating crowns.",
    "why": "Both have a permutation model for the volume, not merely nonnegative traces. The simplex exclusion does not apply to a nonsimplicial join having a simplex as one factor.",
    "compute": "For a simplex the model is its half-open lattice box: unique decomposition into a box point plus nonnegative vertex multiples cancels the determinant equivariantly. For an order polytope the trace at g is e(Q/⟨g⟩)∏_C|C|, with e the linear-extension count. Color by longest-chain height and group linear extensions into maximal monochromatic runs. On each run use the symmetric-group cube permutation set: a run containing j cycles contributes j! times their length product. Summing over fixed run patterns gives the stated trace. The equivariant transfer map gives the same series for the chain polytope.",
    "progress_signal": "These are exact exclusions for every parameter. Searching larger dilations of the standard simplex or larger composite crown rotations cannot produce a counterexample."
  }
]
