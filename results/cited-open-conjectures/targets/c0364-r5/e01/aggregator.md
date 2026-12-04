[
  {
    "idea": "Search rank-six triples with prefix deficits (s₂,s₄)=(1,1) first, then (2,2), where sₖ=Σᵢ≤ₖ(λᵢ+μᵢ−νᵢ).",
    "why": "The two cuts can interact, yet the (1,1) search needs only 20 candidate arrays at scale one and 174 at scale two, independent of partition size. For example, λ=(2,2,1,1,0,0), μ=(8,6,5,3,2,0), ν=(9,8,6,4,2,1) is a coefficient-three control with triangular stretch.",
    "compute": "Let xᵢⱼ count letter i in row j. Enumerate the off-diagonal entries crossing cut 2 or 4, imposing Σᵢ≤ₖ<ⱼ xᵢⱼ=Msₖ at both cuts. The other three cut sums fix x₁₂,x₃₄,x₅₆; content fixes the diagonals. Count nonnegative arrays satisfying Mλⱼ₊₁+Σₕ≤ᵢxₕ,ⱼ₊₁≤Mλⱼ+Σₕ<ᵢxₕⱼ and Σₖ≤ⱼxᵢ₊₁,ₖ≤Σₖ<ⱼxᵢₖ. At fixed M these are linear parameter tests, so whole parameter cells can be searched exactly.",
    "progress_signal": "Retain F(1)=3 and test F(2) against {5,6}. For survivors, F(0),…,F(10) determine the stretch polynomial. If neither law matches, some M from 2 through 18 differs from both; report the triple and the two exact array counts."
  },
  {
    "idea": "Search the four-coordinate rank-five BZ family near, but not on, its explicit fractional-vertex slice.",
    "why": "For λ=(s+3,3,2,1,0), μ=(a,a,b), ν=λ+(1,p,2a+b−2−p−r,r,1), the fractional slice s=p=a−1, r=b can itself be discarded. Its (a,b)=(2,1) member has five isolated boxes and F(1)=5. Every other member adds the Pieri-positive triple ((A),(A,A,B),(A,A,A,B)), A=a−2, B=b−1; adding its integral hive preserves all five seed hives. Nearby boundaries, not this slice, are the target.",
    "compute": "Keep a>b≥1 and valid skew shapes. Let Pⱼ be cumulative letter counts through row j and Rⱼ=MΣₖ≤ⱼ(νₖ−λₖ). Enumerate 0≤u,v≤M with P₁=(M), P₂=(R₂−u,u), P₄=(Ma,Ma−v,Mb−M+v,0), P₅=Mμ. Put P₃=(x,y,R₃−x−y). The LR inequalities on successive differences cut out a polygon in (x,y); count its integer points by summing integer interval lengths between line intersections.",
    "progress_signal": "Find a neighboring parameter with F(1)=3 and check M=2 first. The degree is at most four, so testing M=2,…,6 must produce a single-scale witness if neither law holds."
  },
  {
    "idea": "Test the three-coordinate GL(5) family λ=(a+2h,a+h,a), μ=(b+2h,b+h,b), ν=(r,r,s,t,u), prioritizing t>u.",
    "why": "The repeated top part of ν forces two tableau rows. Unequal bottom parts remove a constraint present in the triangular control a=b=h=1, ν=(4,4,2,1,1). This is the lowest-dimensional proposed search.",
    "compute": "Keep valid triples with equal total size. At scale M put q=M(r−a−2h), d=M(a+b+3h−r). The five row-count vectors are (q,0,0), (Mh,q,0), (x,y,M(s−a)−x−y), (d−x,z,Mt−d+x−z), (0,d−y−z,Mu−d+y+z). Count integer (x,y,z) satisfying nonnegativity, column strictness and ballotness.",
    "progress_signal": "With F(1)=3, the only passing pairs (F(2),F(3)) are (5,7) and (6,10), since F(0)=1 and the degree is at most three. If scales 2 and 3 match different branches, recount at 4: F(4)=4F(3)−6F(2)+11."
  },
  {
    "idea": "Merge the Schur cubes, repeated-factor products and three unequal separated blocks into one three-variable search.",
    "why": "The same 216-term formula covers all of them. The family has both coefficient-three controls and quartic stretches at other parameters, so degree alone does not settle it.",
    "compute": "Choose two-row partitions A,B,C and a target μ of their total size with at most three parts. Set λ=(B₁+C₁,B₁+C₁,C₁,C₁,0,0), ν=λ+(A₁,A₂,B₁,B₂,C₁,C₂). For each permutation triple in S₃³ form E=Σᵢwᵢ(MAᵢ+ρ)−3ρ−Mμ, with (A₁,A₂,A₃) here denoting the three blocks and ρ=(2,1,0). Sum the permutation signs times K(E₁,−E₃). K(u,v)=0 for negative arguments; otherwise, for m=min(u,v), K=(|u−v|+1)binom(m+3,3)+2binom(m+3,4). The separated skew shape makes this an ordinary LR coefficient.",
    "progress_signal": "Filter at M=1, then test M=2,…,6. The kernel bounds the degree by four; both differences already vanish at 0 and 1, so a nonconforming polynomial cannot pass all five tests."
  },
  {
    "idea": "Search five-row shapes with one overlap using reverse Pieri strips.",
    "why": "For λ=(t+r+2−s,r+2,2,1,0), ν=λ+(t,t,r,1,1), the search has a coefficient-three control at (t,s,r;μ)=(3,2,1;6,2,1) and a fractional polytope at (2,1,3;4,3,2). The latter has F(1)=9, so fractionality is a targeting clue, not a certificate.",
    "compute": "Take t>s≥1, r≥1 and three-part μ of the required size. Subtract two ordered weak three-part compositions of M from Mμ, retaining successive shapes that interlace. If the last shape is (A,B,C), add max(0,1+min(Mt,B,2Mt−B)−max(Ms,C,2Mt−A)). This counts the possible second-row lengths after the overlapping block. There are at most binom(M+2,2)² terms.",
    "progress_signal": "At M=1,2 the sums have at most 9 and 36 terms. For F(1)=3 survivors, F(0),…,F(5) decide both identities. Each fixed-scale sum is piecewise affine in the parameters, permitting exact chamber searches without a width cutoff."
  },
  {
    "idea": "Use a rational-hull test on the proposed deformations of the three-hive seed, and reuse it on any noncollinear three-point fiber.",
    "why": "Three noncollinear integer hives span an empty lattice triangle, unimodular in its affine lattice. One rational hive outside that triangle is enough to force a count strictly above the triangular prediction at a computable scale. This is stronger than merely finding a fractional vertex somewhere in the family.",
    "compute": "Start with λ₀=(3,2,1), μ₀=(2,1,1), ν₀=(4,3,2,1), padded to six parts. Add partitions a,b,d with a₆=b₆=0 and dᵢ=aᵢ+bπ₍ᵢ₎ for π=(3,5,1,6,2,4), retaining decreasing d. Enumerate the integral base hives. If exactly three are noncollinear, use rational linear programming on the hive rhombus inequalities to test containment in their triangle, including its affine hull.",
    "progress_signal": "Containment proves the triangular law for that triple. Otherwise take an outside vertex of denominator q: its dilation is an extra integral hive beyond the binom(q+2,2) triangle points. Count all hives at q to give the exact certificate."
  },
  {
    "idea": "Merge the one- and two-unit middle-cut searches, including the double-Horn-facet subfamily, by conditioning on the crossing tableau entries.",
    "why": "For a rank-six 3|3 cut of deficit one there are only nine crossing patterns at scale one; deficit two gives 45. The extra mixed-facet condition can be used as a parameter filter without a separate Weyl-permutation sum. The rank-five 2|3 cut is cheaper still.",
    "compute": "Enumerate the nonnegative crossing block with prescribed total Msₖ. Subtract its contributions from all prefix cuts. In each remaining three-index block with residual cuts A,B, the internal flows are (A−u,u,B−u); a two-index block has a unique internal flow. Recover diagonals from content and apply the LR inequalities. For the 3|3 split these give separate integer intervals for the two internal variables; sum the products of their lengths. The rank-five proposal with both end deficits one works likewise, leaving just the middle three-index block.",
    "progress_signal": "Try deficit one before two, retaining F(1)=3 and checking F(2). For survivors the rank-six degree bound is ten and the rank-five bound is six. Interpolate exactly, then recount at a scale where the result differs from both laws."
  },
  {
    "idea": "Merge the five- and six-row overlap bands into one row-array search, prioritizing five rows and one excess large letter.",
    "why": "All these proposals vary the same constraints: which columns force large letters and where ballotness allows the remaining letters. The five-row slice with three runs of b height-three columns and μ₃+μ₄=3b+1 releases exactly one large letter at scale one, giving a narrow first search.",
    "compute": "Start with λ=(4a,3a,2a,a,0), νᵢ=λᵢ+2a+b, μ=(6a+b−d,4a+b+d−1,3b+1−r,r), with a≥b≥1, 0≤d≤a and valid μ. Count sorted row-multiplicity arrays with fixed margins, column strictness and ballotness. Reuse that counter for alternating offsets and six-row double/triple bands; no cell expansion or rectification enumeration is needed.",
    "progress_signal": "The seed (a,b,d,r)=(1,1,0,2) gives the triangular law, not a counterexample. Filter its neighbors at scales 1 and 2. With at most four letters the degree bounds are six for five rows and nine for six rows, so exact survivors can be decided by interpolation."
  },
  {
    "idea": "Test five-row ribbons beyond the forced-one-per-column boundary.",
    "why": "For row lengths aᵢ≥2 and target μ=(Σaᵢ−b−c−1,b,c,1), the control (b,c)=(2,1) obeys the triangular law. Taking b+c>3 removes its forced filling while preserving a sparse determinant.",
    "compute": "Set λᵢ=Σⱼ>ᵢ(aⱼ−1), νᵢ=λᵢ+aᵢ. Expand skew Jacobi–Trudi: for permutation π use dᵢ=M(νᵢ−λπ₍ᵢ₎)−i+π(i), discarding negative indices. Sum sign(π)K_{Mμ,d}, counting each Kostka number by integer interlacing chains with the specified level sums. At most 16 determinant terms survive.",
    "progress_signal": "Retain F(1)=3 outside the control. Six free chain coordinates bound the degree by six, so F(0),…,F(6) distinguish the two polynomial identities; certify any mismatch by the signed count at a scale violating both."
  },
  {
    "idea": "Reserve the genuinely mixed Horn-wall family for the more expensive ten-height hive search.",
    "why": "Its unit slack is not a prefix deficit, so the cheap crossing-block counts do not directly apply. It tests a different restriction: several rhombus slacks may share the total M after dilation.",
    "compute": "Take λ=(2t+1,2t,t+1,t,1,0), μ=(8s+3+v+w,4s+1,3s,2s,s,0), ν=(2t+4s+2,2t+4s+1,t+3s+1+v,t+3s+1,2s+1+w,2s+1), with t≥1, s≥0 and 0≤v,w≤t+s. Count integer hives using the scaled partition prefix sums on the three sides and obtuse-sum ≥ acute-sum on every unit rhombus.",
    "progress_signal": "The control (t,s,v,w)=(2,0,0,0) is triangular. Search deformations for exactly three base hives, then apply the triangle-containment test when noncollinear, or exact counts through degree ten otherwise. No listed control violates the conjecture."
  }
]
