[
  {
    "idea": "Test the entire variable-width theta-pencil family from two polynomial computations per sign pair. Orient three paths of lengths (2,3,4) from u to v, with respective gain products (1,σ,τ), where σ,τ∈{−1,1}. Use columns e_i−g e_j, add e_u, and add e_z−j e_u for 0≤j<m, m≥2.",
    "why": "This has the best payoff per computation: the two switches affect a common cycle, and every flag distinguishes at most one pencil column before it contains the whole pencil. Thus every flag count, and hence H_m, is affine in m.",
    "compute": "For each sign pair compute H_2 and H_3 by direct inversion: h(E)=1 and h(F)=Σ_{K>F}h(K)(−1)^(rk K−rk F)[Σ_{F≤W≤K}μ(F,W)x^(rk W−rk F)]/(x−1), with H=h(bottom). Set H_m=H_2+(m−2)(H_3−H_2). Squarefree-factor over Q(m), isolate exceptional parameters from denominators, leading coefficients, discriminants and pairwise resultants, then test one integer per remaining range and specialize separately at exceptional integers. Finite follow-ons are the (2,3,5) theta with both terminals anchored, the (2,3,2,4) paths with all vertices anchored and products (+,−,σ,τ), and the (2,3,4,4) paths with products (1,s,t) on the first three, s∈{1,2}, t∈{1,3}, and both edge signs throughout the fourth.",
    "progress_signal": "The pencil seed should give constants m(18,22,23,24) in order (++,+−,−+,−−). The decisive output here and below is an explicit parameter, the independently inverted H, and Sturm variations at both infinities whose drop is less than deg(H/gcd(H,H′)). Otherwise this test can exclude every integer width, not just sampled widths."
  },
  {
    "idea": "Put a four-element circuit on the shared slots of the four-block cycle. Start with four slots per block, cyclic overlap sizes (a,1,1,1), a∈{1,2}, no other overlaps, and one marked slot per overlap. Switch between free slots and forbidding all four marks together; truncate to rank 9.",
    "why": "Only 625 count vectors are needed at block sizes (4,4,4,4). The first three blocks span at three switch settings but form a hyperplane at the fourth. Neither this truncation nor the dependent-slot switch is covered by the cycle exclusions.",
    "compute": "For circuit switch ε∈{0,1}, let p(J) be the number of slots incident to J minus ε if their union contains all marks. For counts b use r(b)=min(9,min_J[p(J)+Σ_{i∉J}b_i]). Keep b as a flat type iff every available increment raises rank. Count flags using ∏_i binom(b_i,c_i) lower subsets of type c inside b. Test all four corners, then permutations of sizes (4,5,7,9).",
    "progress_signal": "Reproduce the mixed difference −222 in H(0) at the seed, then Sturm-test the four actual polynomials. The mixed difference checks the implementation; it is not the root test."
  },
  {
    "idea": "Glue two independently switchable rank-5 paving wings by a matroid 2-sum. Start with (n_i,|H_i|)=(7,5),(8,6), with p∈H_i. Each wing is either uniform or has rank min(5,|X|,4+|X∖H_i|).",
    "why": "The rank-5 paving exclusion does not pass to this rank-9 sum. Four points of H_i∖{p} on each side give a union of rank 7 only when both switches are on. Four exchangeable element classes make the seed inexpensive.",
    "compute": "Off p, use r(X)=r_1(X_1)+r_2(X_2)−1[p∈cl_1(X_1)]1[p∈cl_2(X_2)]. Enumerate flat count types and expand to 5≤|H_i|≤8, 2≤n_i−|H_i|≤5. For less symmetric wings use F_5×{0,…,m_i−1}, m_i∈{2,3}: exclude from the five-element bases each contained full graph of a polynomial of degree ≤3, independently retain or relax the zero graph, and glue at (0,0). Start with (m_1,m_2)=(2,2).",
    "progress_signal": "The simple seed should give H(0)=(325,310,290,276) in order (00,10,01,11). For the polynomial-graph wings the mixed characteristic polynomial is z²−z. In both cases test H of the sum, not either wing or the mixed difference."
  },
  {
    "idea": "Add a polymatroid defect to a slot overlap before free expansion. Set v(∅)=0, v(i)=2, v(12)=4−δ, v(34)=4, other pair values 3, and all larger values 4. Use slot-set sizes (3,3,3,4) with consecutive overlaps (1,b,1,1), no others, δ∈{0,1}, b∈{1,2}.",
    "why": "Unlike the excluded additive defect model, the proper flat on blocks 1,2,3 changes rank with b while its lower interval sees δ. The seed has only 1,512 count vectors and an exact interaction check.",
    "compute": "Put p(J)=v(J)+|⋃_{i∈J}C_i| and r(a)=min(12,min_J[p(J)+Σ_{i∉J}a_i]). Test all corners at sizes (5,5,5,6), then double each block separately. For fixed nested flats of types a≤c, weight intermediate flat type z by ∏_i binom(c_i−a_i,z_i−a_i) in interval inversion.",
    "progress_signal": "At the seed, the change in H(0) from turning on δ is 540 greater at b=2 than at b=1. Verify that integer first; then obtain a root count for each specialization."
  },
  {
    "idea": "Census signed K_{3,6} first, then test the two-parameter rational-gain K_{3,6}. Use columns e_j−g_{ji}e_{v_i}. For signs, normalize the middle row to +1 and classify the six right vertices by their four remaining sign types.",
    "why": "The signed census is smaller than the proposed 80 vectors: left-vertex sign switches act by translations on the four types, and row permutations permute the three nonzero types. Together they induce S_4, leaving just eight multiplicity partitions of 6 into two to four parts. The one-type graphic case is already excluded.",
    "compute": "For the rational family take g=2^w with exponent rows (0,0,0,0,0,0), (0,s,t,0,1,3), (0,1,−1,2,0,4). Enumerate the lines where a nonconstant signed cycle-exponent sum vanishes. Test each integral intersection, one integral point on each line away from intersections if available, and one point off all lines. These exhaust the integer balance patterns. In both families rank is 9 minus the number of balanced components, isolated vertices included.",
    "progress_signal": "For the signed seed with s_36=−1 and all other signs initially positive, flipping s_12 and s_13 should give mixed H(0) difference −332. A Sturm deficit gives an explicit sign matrix or integer pair; full counts across the representatives exclude both specified families."
  },
  {
    "idea": "Change triple overlaps while fixing every singleton and pair rank. On each of triples 123 and 234 independently choose three pair slots or one triple slot plus three singleton slots. Add one {i,5} slot for each i=1,…,4 and four singleton slots for block 5. Truncate to rank 13.",
    "why": "This tests information invisible to every pair-overlap comparison. The union of blocks 1–4 has rank 10+s+t for switch states s,t∈{0,1}; it is a coatom only at (1,1). The first test needs 5,184 count vectors.",
    "compute": "Start with n=(3,5,5,3,8), then n=(3,7,5,3,12). With p(J) the number of slots incident to J, use r(a)=min(13,min_J[p(J)+Σ_{i∉J}a_i]). Enumerate flat types by single increments and count flags with binomial multiplicities to compute the four gamma polynomials.",
    "progress_signal": "First determine whether G_11−G_10−G_01+G_00 is nonzero: the coatom switch alone does not prove that it survives flag summation. Test each G for a squarefree Sturm deficit and confirm any deficit on the directly inverted H."
  },
  {
    "idea": "Dualize a sparse paving matroid after expanding a balanced or unbalanced marked transversal. On [5]×F_q exclude precisely the five-element transversals whose coordinates sum to zero. On the marked transversal (0,0,0,0,b), b∈{0,1}, replace point i by m_i parallel copies, then dualize.",
    "why": "The two markings have identical incidence counts through every four marked points. Only the five-way incidence changes. Its contribution to the dual constant term is known, and q=2 keeps the class-count search small.",
    "compute": "At q=2 start with m=(2,2,2,2,2), then compare (2,2,2,2,4) and (2,2,2,3,3) at dual rank 12. For class capacities c and selected counts z set U={j:z_j<c_j}; the dual rank is Σz_j−5+rk_base(U). The base rank is min(5,|U|) except on an excluded transversal, where it is 4. Use the resulting flat types and binomial flag counts.",
    "progress_signal": "Check H_{b=0}(0)−H_{b=1}(0)=−∏_i(m_i−1). The equal-rank comparison then tests whether distributing the same number of extra copies differently changes the root count, rather than merely the degree."
  },
  {
    "idea": "Thin both sides of infinity in rank 5 and tilt the affine slices. Over K retain the infinity points represented by nonzero vectors in F_p^4 and the affine points z with z_1+λz_2∈D. Compare λ=0 with a field generator.",
    "why": "The orientations have equal point counts but respectively p²+p+1 and p+1 retained directions parallel to a slice. The full-infinity separator does not apply. This family has the cheapest exact failure criterion, although enumerating subspaces becomes more expensive beyond F_4.",
    "compute": "Start with K=F_4, p=2, D={0}, F_2, and F_4∖{0}. Extend to every nonempty proper D in F_9 with p=3, and half-size D in F_8 with p=2; translations and nonzero scalar multiples of D need only one representative. Keep ambient subspaces spanned by the retained points they contain. From flag counts compute A=β(1234), B=β(234)+β(134)+β(124), C=β(24).",
    "progress_signal": "Look for the exact integer inequality B²−4AC<0. Record K, λ, D and (A,B,C), and verify H=A(1+x)^4+Bx(1+x)^2+Cx² by inversion. Equality or loss of the old separator is not a counterexample."
  },
  {
    "idea": "Use the Pappus/non-Pappus switch inside a matching-slot matroid. Let P have rank 3 with three-point lines 123,456,157,247,168,348,269,359 and optionally 789. Block i can use numbered slot i or private slot g(i); occupied numbered slots must be independent in P.",
    "why": "This differs from the previously tested dual parallel expansions. A line dependency and a private-slot collision can repair the same rank deficiency inside a proper flat. Each block has rank two, so increasing its size does not increase the number of flat count types.",
    "compute": "First use g(i)=i for i≤6, g(7)=g(8)=1, g(9)∈{1,2}, at rank 9. Then use all distinct private slots versus g(8)=g(9) with the others distinct, truncating to rank 10. Before truncation the rank is min_J[rk_P(J)+|g(J)|+Σ_{i∉J}a_i]. Start with two elements per block; vary the last three sizes in {2,3,4} for rank 9 or {2,3,5} for rank 10. Flat counts per block are only 0, 1 or the full size.",
    "progress_signal": "In the rank-9 seed, counts (1,1,2) on blocks (7,8,9) have rank 3 only when 789 is dependent and g(9)=1, otherwise 4. Determine whether this local interaction survives in G, then certify roots of each actual polynomial."
  },
  {
    "idea": "Group the two-edge paths of K_{2,n} by gain, with and without vertex anchors. For leaf i use e_i−e_u and e_i−g_i e_v, with distinct positive integer gains assigned by multiplicity partition. In the anchored version also take every coordinate unit column.",
    "why": "Gain equality controls all balanced four-cycles sharing a path. Multiplicity partitions remove redundant assignments and both versions have closed constant-term checks. The larger anchored cases are lower priority because they have more columns and local occupancy states.",
    "compute": "Without anchors test partitions of 7≤n≤12 into h=3 or 4 parts. Subset rank is t+min(2,k), where t counts touched leaves and k counts distinct gains among leaves with both columns selected. With anchors test every partition for n=7,8,9; rank is n+2 minus the number of balanced edge components containing no selected anchor. Group leaves by gain and local selected-column pattern for flag counting.",
    "progress_signal": "For parts p_j, check H(0)=1+(h−1)2^n−Σ_j 2^(n−p_j) without anchors and H(0)=(h+1)3^n−Σ_j 2^p_j·3^(n−p_j) with anchors. Report a counterexample only for a partition and anchor choice whose full polynomial has a certified root deficit."
  }
]
