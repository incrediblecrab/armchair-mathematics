[
  {
    "id": "H1",
    "idea": "Test the mixed-field tower proposed in the log: in F_Q^7 take all binary projective points, all F_q-points in the first five coordinates, and all F_Q-points in the first three. Use (q,Q)=(4,16) as the three-density case and (2,4),(2,16),(4,4) as controls.",
    "why": "On entering a larger field, points acquire dependencies that freely added labels do not have. The relevant question is whether two gamma roots collide, not whether they move past a fixed separator as they already do in homogeneous projective geometries.",
    "compute": "Avoid enumerating ambient flats. Write U=F_Q^5. A spanned flat X has a spanned middle section Y=X∩U and a projection of binary dimension j≤2, with binary lifts. Put b(Y)=dim_F2(Y∩F_2^5). For each spanned Y'≤Y, the number of subflats of X with section Y' and projection dimension i is GaussianBinomial(j,i;2)·2^{i(b(Y)−b(Y'))}: choose the projected subspace, then its lifts modulo Y'. Enumerate middle sections by the same construction over F_q above F_Q^3, retaining their binary intersections. Use these multiplicities in Propositions 4.6–4.7 to compute H* and its gamma cubic g exactly.",
    "progress_signal": "A negative cubic discriminant is decisive: report the field pair, full H*, and integer discriminant, and check g independently by flag counts. If all four pass, compare disc(g)/(g₁²g₂²), where gᵢ=[zⁱ]g. This distinguishes a change in relative root spacing from a mere rescaling of z."
  },
  {
    "id": "H2",
    "idea": "Search graphic matroids of K_{a,b} joined to a clique K_c, from highly unbalanced to balanced bipartitions. Start with 2≤a≤8, a≤b≤18, and 0≤c≤4.",
    "why": "A singleton on either independent side misses every other vertex on its side. As soon as a connected flat block meets both sides, contracting it produces a universal vertex. Thus the rank at which a flag first forms a mixed block changes every subsequent contraction; varying a,b,c changes the frequency of that event.",
    "compute": "Memoize H* by (a,b,c); every contraction simplifies to another such state. A flat is a partition into connected blocks. The multiplicity of target (i,j,k) is a!b!c! times [s^a t^b u^c] of (s^i/i!)(t^j/j!)(exp(s+t+u)−exp(s)−exp(t)+1)^k/k!. The last factor counts blocks containing a clique vertex or meeting both sides. With N=a+b+c and d=N−i−j−k, compute H(a,b,c)=(-x)^{N−1}−Σ multiplicity·(-1)^d(1+x+⋯+x^d)H(i,j,k), summing d>0 with one-vertex base 1. This upper-interval recursion follows by multiplying H*=F*·(ζ^rev)^sgn on the left by (F*)⁻¹.",
    "progress_signal": "For each distinct gamma polynomial, compare the negative-root Sturm count of its square-free part with the degree of that part. A deficit, together with the graph parameters and exact H*, certifies failure. Full counts certify the entire stated finite box without enumerating its graphs' flat lattices."
  },
  {
    "id": "H3",
    "idea": "Use triangle-boundary matroids with two overlapping copies of the six-vertex triangulation of the real projective plane. Vary faces that couple the copies, and compare the same integer boundary matrix over F_2 and F_3.",
    "why": "The ten faces of either projective plane have rank 9 over F_2 but 10 over F_3. This discrepancy occurs on proper subsets, not just at the top rank. The copies share five faces, and triangles using both apices introduce relations between them, so adding two independent rank corrections is not justified.",
    "compute": "On vertices Z/5 plus u,v, take B_i={i,i+1,i+3} and both {u,i,i+1},{v,i,i+1} for every i modulo 5. Add two distinct faces {i−1,i,i+1} and two distinct faces {u,v,j}, varying the two index pairs independently. Use oriented edge-by-triangle boundary columns. Contract either {B_0,B_1,B_2} or {B_0,B_1,B_3} by quotienting by their column span in the chosen field. Each instance has just 16 remaining columns. Reduce by dihedral symmetry, enumerate flats from the 2^16 subset ranks, and compute g by Theorem 4.9.",
    "progress_signal": "The projected ten-face cores must have ranks 6 and 7 respectively; this checks that contraction preserved the intended characteristic difference. A counterexample requires the field, added faces, contracted triple, full H*, and a square-free Sturm deficit. If all pass, determine whether the gamma difference between fields depends on the placement of the added faces rather than merely their counts. Such dependence would establish an interaction, not a counterexample; the evidence so far favors the conjecture."
  }
]
