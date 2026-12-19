[
  {
    "idea": "1. Start with paired binary lifts in C₂ʳ ⊕ C_q. For q=4 use the pairs (e_i,0),(e_i,1), with r=8h and seven marks, or r=8h−1 and eight marks (h≥1). The latter includes the two-atom proposal. In both cases T=8h+4. Then try q=2ᵃ≥8, r=2mq, T=r+q, with the five proposed extra types of total multiplicity 2q−1.",
    "why": "The seven-mark proposals are duplicates. This family has both a one-term-short obstruction and a cheap exact test at the required length. For larger q, subtract 1 from every last coordinate and multiply it by (q/2−1)⁻¹ mod q: this normalizes the core heights 1,q/2 to 0,1 without changing any T-term zero sum.",
    "compute": "For extra-type counts x, let l=Σx_j, A be their normalized height sum, and w the Hamming weight of their binary sum. Put d=(T−l−w)/2. This branch contributes iff d is an integer in [0,r−w] and the least residue of −A−d mod q is at most w. Indeed, d whole pairs and w singletons are forced, and any number from 0 to w of those singletons can have height 1.",
    "progress_signal": "At q=4, a row histogram and mark heights failing all 128 or 256 subset tests certify N_T=0. Start with r=8 and r=7. The six-mark near miss is a control, not a counterexample; none of the supplied parameters certifies one."
  },
  {
    "idea": "2. Search cyclic ternary templates by transfer matrix. Start with H=C₃², h=9a+5 blocks, two copies of each ±basis direction per block twisted into the next by v_u∈H, and mark e₁ in block one. Then test four width-two scalar templates per site in C₃ʳ, r=9a+7, one template fixed to e_i, with mark c e₁+d e₂.",
    "why": "The block family has only 9⁴ twist choices and nine states, and starts from an exact odd-length obstruction before the mark is added. Unlike a rank-by-rank subsequence search, one finite automaton can decide all ranks for a fixed template.",
    "compute": "At each site enumerate indexed local subsets. Retain transitions clearing the current coordinate and pass their remaining contributions forward; label each by selected length. Test closed paths separately with and without the mark. The target is 4h+1 for H-blocks and 2r+1 for scalar sites. The rational two-atom variant uses the same test: after clearing its unit denominator g, the four templates are g,g(1+X),f,f(1+X), with mark g(1−X). Degree at most four needs only 81 carry states; enforce gcd(fg,Xʳ−1)=1.",
    "progress_signal": "Both marked and unmarked target coefficients must vanish for the same template and rank. If small ranks all pass, compute the semilinear set of attainable (number of sites, selected length) for each mark choice and intersect the two missing-length sets with the prescribed rank progression."
  },
  {
    "idea": "3. Merge the one-shared-residue ternary constructions. In C₃ʳ, r=9a+7, start with two e_i and one each of −e_i+α_i v, −e_i+β_i v per coordinate, plus mark h. Also allow the proposed variable multiplicities of e_i,−e_i,v−e_i for v=Σe_i. The shared-f blocks on ±e_i, ±(e_i+f) use the same calculation with v=f and an empty private block at f.",
    "why": "All three perturb the same doubled-sign parity obstruction. They differ in their local letters, not in the global search: only one ternary residue couples the coordinates. Appending a mark to the untwisted doubled signs alone always repairs the obstruction, since two terms per coordinate can realize −h.",
    "compute": "Write each local letter as s e_i+λv. Keep 4r unmarked terms and target T=2r+1; for the shared-f construction use its ranks r=3m+1, m≥2, 3∤(2m+1). Branch on mark flag ε and total selected λ-residue t. At site i keep local subsets with Σs+t v_i+εh_i=0 mod 3, recording (length,Σλ mod 3). Test whether their sum can equal (T−ε,t) by a length/residue DP or by integer counts of outcomes per coordinate type.",
    "progress_signal": "A type histogram failing all six branches certifies N_T=0. In the two-twist version there are only 81 coordinate types, and choosing the two twisted-term flags forces the number of positive basis copies."
  },
  {
    "idea": "4. Test two signed defects in C_q⁵, q=3ᵃ≥9. Take α_i copies of e_i, β_i of −e_i, and v,w copies of b=(1,1,−1,−1,−1), c=(−1,1,1,−1,−1). All multiplicities are below q and total 10q−5; the target is 5q.",
    "why": "The unperturbed opposite bases miss the odd target by parity and are five terms short. Only two new selected counts are needed to test whether redistributed multiplicities preserve the gap.",
    "compute": "Enumerate j=1,…,5 and h∈{−2,…,2}⁵ with Σh_i=5−2j. For defect counts 0≤s≤v, 0≤t≤w, set d_i=s b_i+t c_i−qh_i, L_i=max(0,d_i), U_i=min(β_i,α_i+d_i). A target selection exists iff some branch has L_i≤U_i throughout and ΣL_i≤jq−s−t≤ΣU_i. This is exact because the negative basis counts range independently over integer intervals; the negative block must supply a multiple jq of terms.",
    "progress_signal": "Start at q=9. A multiplicity vector with no integer point (s,t) in any branch gives N_{5q}=0. For larger q each branch remains a two-variable feasibility test."
  },
  {
    "idea": "5. Use six bridge types in C₄² ⊕ C₂ʳ, with odd k≥5 and r=4k−7. Take three copies of each order-four basis vector, one of each binary basis vector, and positive odd bridge multiplicities m_j totaling 4k. Bridge j has binary column M_j and cyclic coordinates a_j,b_j with b_j=1−a_j−2 wt(M_j) mod 4; require rank(M)=6.",
    "why": "The character sending both long basis elements to 1 and every involution basis element to 2 forces the selected binary weight to be divisible by four. The zero-parity branch is already impossible. Every candidate has the required 8k−1 terms, and testing it costs at most 4096 residue vectors regardless of rank.",
    "compute": "For u∈{0,1,2,3}⁶ with u_j≤m_j, put B=wt(M(u mod 2)), A₁=[−a·u]₄, A₂=[−b·u]₄, t=4k−B−A₁−A₂, L=Σu_j, U=Σ(m_j−[m_j−u_j]₄), using least residues. A selection exists iff some branch has 4|B, L≤t≤U and t≡L mod 4.",
    "progress_signal": "Search the 64 row-pattern multiplicities of M rather than labeled matrices. A profile and cyclic tags rejecting every residue vector certify N_{4k}=0."
  },
  {
    "idea": "6. Test paired ternary generators with two shared relations. For r=9a+7 choose spanning profiles a_i,b_i∈F₃², set R={(λ·a_i)_i:λ∈F₃²}, and work in (F₃ʳ/R) ⊕ F₃². Take two copies each of (±(e_i+R),b_i) and a mark (h+R,u).",
    "why": "This retains the parity obstruction in the unmarked zero-relation branch while allowing two relations and two tags to compete. It is a broader search than a single shared twist, but still needs only 18 branches per profile.",
    "compute": "For each ε∈{0,1}, λ∈F₃² set d_i=λ·a_i−εh_i. Group sites by tag b. If n₀,n₁ sites in a group have d_i zero and nonzero respectively, their total deviation D_b from two selected terms per site fills [−2n₀−n₁,2n₀+n₁], with even parity required only when n₁=0. Test the nine integer deviations for ΣD_b=1−ε and ΣD_b b=−2Σ_i b_i−εu mod 3.",
    "progress_signal": "Start at r=7. Infeasibility of all 18 interval systems for one profile gives N_{2r+1}=0; ruling out only the zero-relation branch does not."
  },
  {
    "idea": "7. Combine the capacitated-grid searches. Start with the 16 binary vertices of C_q⁴, q=3ᵃ≥9, each multiplicity below q, total 8q−4, target 4q. Prioritize the planted subfamily with q/3 zeros and 2q/3 copies of each 1−e_i. Its five prescribed cells form a 3q-term atom; it is not a separate search space.",
    "why": "The cube excludes q-term zero sums, and its planted atom cannot be extended by q terms. A common integral-flow certificate also handles the 4×3 dyadic grid in (C_q ⊕ C_{q/2})² and the tagged 3×4 ternary grid in C_q⁵ ⊕ C₃².",
    "compute": "For the cube, enumerate the 625 coordinate sums qh, h∈{0,…,4}⁴. Splitting vertices into two-bit row and column labels leaves one free integer per margin vector. Test nonnegative margins and every cut R(I)−C(J)≤M(I,Jᶜ). In the dyadic grid use rows u∈{0,1}², columns v=00,10,01 and labels (u,v₁+u₁u₂,v₂); at total 6q−4 and target 3q only the selected 11-row total is free once coordinate sums are fixed. In the ternary grid use rows 10,01,11 and columns 0,e₁,e₂,e₃, total 10q−1 and target 5q. Enumerate q-divisible margins and the 81 upper-left residue vectors in the rank-two tag kernel; complete residues from the margins, subtract them and divide by three before applying cuts.",
    "progress_signal": "A matrix for which every margin case has empty integer parameter region certifies zero target count by integral max-flow. Test the planted cube before searching all 16 multiplicities; absence of q-term blocks alone is not a hit."
  },
  {
    "idea": "8. Merge both K₆ multigraph proposals. Use m_ij<q copies of each edge incidence vector with one coordinate dropped, in C_q⁵. Test (q,k)=(5ᵃ,6), a≥1, at total 11q−5, and (3ᵃ,5), a≥2, at total 10q−5.",
    "why": "The same six-vertex factor test decides both. The 5-adic case has the stronger motivation: q-zero-freeness is necessary at k=6. Removing a q-sum would leave 10q−5 terms, and lifting them with last coordinate 1 into C_q⁵ ⊕ C_{5q} forces a disjoint 5q-sum by the p-group Davenport formula. The edge caps exclude q-sums.",
    "compute": "Enumerate degree profiles d_i∈{0,…,4}, Σd_i=2k. A target selection is exactly a multigraph factor of degrees qd_i; the omitted degree follows from the total. For each profile use Tutte's factor test on the 3⁶ disjoint set pairs A,B. A rejecting cut satisfies qd(A)+Σ_{v∈B}(deg_{M−A}(v)−qd_v)<h, where h counts components C outside A∪B with qd(C)+edges(C,B) odd.",
    "progress_signal": "Start at q=5. A single multiplicity matrix with one rejecting cut for every degree profile is a directly checkable N_{kq}=0 certificate, including at k=6 above the predicted threshold of five."
  },
  {
    "idea": "9. Combine the two-maximal-atom exchange searches in C₂ ⊕ C_q³ (q=2ᵃ≥4) and C₄ ⊕ C_q⁵ (q=2ᵃ≥8). For a basis B of orders d_i use U_B consisting of d_i−1 copies of each basis element and one mark ΣB. Pair a standard atom with one from an automorphic basis. In the first group also test the proposed opposite triangular flags with caps and closing terms.",
    "why": "In both groups the target is D+1 and the sequence has length 2D. Thus the same exchange equation tests every possible target factor. The displayed atom lengths alone provide no obstruction, so this ranks below the parity-based searches.",
    "compute": "For basis change P, enumerate mark bits ε,η. Test digits 0≤x_i,y_i<d_i for x+ε1≡P(y+η1) rowwise modulo d_i and Σ(y_i−x_i)+η−ε=1. For flag atoms instead enumerate bounded layer counts and the cap/closing bits to obtain each selected sum and length. In either case one removes X from the first atom and inserts Y from the second.",
    "progress_signal": "A basis matrix or explicit pair of flag profiles with no equal-sum exchange satisfying |Y|=|X|+1 certifies N_{D+1}=0. For fixed integer basis parameters, bounded carries also permit an all-exponent test."
  },
  {
    "idea": "10. Test five pair-sum palettes in C₂^{4n−1} ⊕ C_n², n=2ᵃ≥4. Partition binary basis sites into five types of sizes 1≤m_j<n. At each type-j site put three lifts with heights a_j,a_j+u_j,a_j+v_j, requiring u_j,v_j independent mod 2 for at least one type.",
    "why": "Binary cancellation reduces a target of length 6n to exactly 3n pairs on distinct sites. The palette search is broad, but verification of a proposed parameter uses only 15 pair counts and two carries.",
    "compute": "Let p_j range over 2a_j+u_j, 2a_j+v_j, 2a_j+u_j+v_j. Test nonnegative counts x_jl with Σ_l x_jl≤m_j, Σ_jl x_jl=3n and Σ_jl x_jl p_jl=nz for z∈Z². Every feasible table is realizable on distinct binary sites.",
    "progress_signal": "At n=4 the type sizes are forced to be (3,3,3,3,3), removing one search dimension. Infeasibility for explicit palettes certifies N_{6n}=0 at the required sequence length 12n−3."
  },
  {
    "idea": "11. Test eight binary fibers in C_{3q}³ ⊕ C_q³, q=3ᵃ≥3. Above each v∈{0,1}³ use heights b_v,b_v+u_v,b_v+w_v with multiplicities q+1+δ_v,q−1,q−1; δ_v=1 at 000 and 111 only. Require u_v,w_v independent mod 3 in each fiber.",
    "why": "This gives the exact required length 24q−6 and excludes every 3q-term zero sum. It ranks last because the deciding target is 12q, and the many independent fiber parameters make searching substantially harder than checking a candidate.",
    "compute": "For selected multiplicities x_v,y_v,z_v within the stated bounds put t_v=x_v+y_v+z_v. Test Σt_v=12q, Σt_v v≡0 mod 3q, and Σ(t_v b_v+y_v u_v+z_v w_v)≡0 mod q. For fixed integer palettes the carry ranges are bounded independently of q, so exact integer feasibility can also be projected onto q and intersected with powers of three.",
    "progress_signal": "An explicit palette and exponent with the 12q system infeasible would certify a counterexample. The established 3q exclusion is not that certificate, and a negative search in this or any other listed family would not prove the conjecture."
  }
]
