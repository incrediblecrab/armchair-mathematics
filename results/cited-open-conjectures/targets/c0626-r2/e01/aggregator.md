[
  {
    "idea": "Reduce the seven-extra-term search in G=C₂ʳ⊕C₄ to the single rank r=8. Put (eᵢ,0),(eᵢ,1) on each axis and append seven terms (dⱼ,aⱼ). The two proposals for this construction are identical.",
    "why": "This has the strongest cost reduction: a witness at any allowed r=8m implies one at r=8. For r≥16, take 15 rows of the binary matrix with columns dⱼ. Lifting each row v to (v,1) in C₂⁷⊕C₈, whose Davenport constant is 15, gives eight rows with XOR zero. Delete those axes. Any target selection in the smaller instance extends: if its extras require singles on w deleted axes, w is even. Take w/2 singles of each cyclic label and (8−w)/2 whole pairs. This restores eight terms and adds 4≡0 in C₄.",
    "compute": "At r=8 the sequence has length 23 and the target is D=12. For each of the 128 subsets J of extras, let w be the Hamming weight of XORⱼ∈J dⱼ, A=Σⱼ∈J aⱼ, and b=(12−|J|−w)/2. J succeeds exactly if b is an integer in [0,8−w] and the least residue of −A−b modulo 4 is at most w.",
    "progress_signal": "An explicit eight-row matrix and seven labels failing all 128 tests certify N₁₂=0. Exhaustive infeasibility at rank eight eliminates the entire unbounded-rank family."
  },
  {
    "idea": "Merge the two rank-two ternary inverse-pair deformations and search only r∈{7,10,16,19}. Use two copies each of eᵢ and Feᵢ, plus g, where F=−I+UVᵀ over F₃, VᵀU=2I₂, and Vᵀ(g−1)≠0.",
    "why": "The marker condition blocks the obvious repair of the inverse-pair parity obstruction. The rank cutoff is exact: encode row i by (vᵢuᵢᵀ,vᵢ,vᵢgᵢ,1) in C₃⁸⊕C₉, whose Davenport constant is 25. Among 25 rows a nonempty zero sum deletes 9 or 18 rows while preserving VᵀU, Vᵀ1 and Vᵀg. The test below shows that any hit after deletion extends by taking δᵢ=0 on the deleted rows. Thus a smallest witness in either proposed rank class has r<25.",
    "compute": "For each marker flag ε and t∈F₃², let dᵢ=2 if uᵢ·t+εgᵢ=0, and 1 otherwise. Test δᵢ∈{−dᵢ,0,dᵢ} with Σδᵢ=1−ε and Σδᵢvᵢ=Vᵀ(1−εg). Here δᵢ is the selected length at index i minus two; each allowed value gives exactly one locally cancelling multiplicity pair for the guessed t. A Boolean sumset DP needs only an integer length and two ternary residues.",
    "progress_signal": "All 18 terminal states absent for a supplied row multiset certifies N₂ᵣ₊₁=0 at length 4r+1. Search ranks 7 and 10 first; ranks 16 and 19 complete the family."
  },
  {
    "idea": "Try to extend the one-term-short private-pair obstruction in C₂^(q+1)⊕C_q², starting at q=4. Give q+1−b pairs label (1,0) and b pairs label (1,1), where 2≤b≤q−1; a pair is (eᵢ,0),(eᵢ,label).",
    "why": "There is an exact negative control, not just a parity heuristic: b=2 and a core of 3q−1 zeros and q−3 copies of (0,1) miss 3q at length 6q−2. The full search needs to gain only one term, and each candidate has a small exact test.",
    "compute": "For q=2ᵃ≥4 use core types (0,0),(0,1),(h,d),(h,d+s) with capacities c₀,…,c₃ totaling 4q−3. Let i,j count whole pairs of the two labels, in [0,q+1−b] and [0,b]. Test 0≤xₗ≤cₗ, 2(i+j)+Σxₗ=3q, i+j+h(x₂+x₃)=0 mod q, and j+x₁+d(x₂+x₃)+s x₃=0 mod q. Two carry variables turn this into eight-variable integer feasibility.",
    "progress_signal": "Reproduce the short control, then require infeasibility at full core length. Only the latter gives N₃q=0 at 6q−1, with D=3q."
  },
  {
    "idea": "Screen the 70 cyclic Boolean mask sets in C₃ʳ. For r=9h+7, take all translates of four distinct subsets of {0,1,2,3} containing 0, plus the indicator of an interval of length 5≤d<r.",
    "why": "There are only 70 bulk templates and 140 template/interval choices at r=7. The terms are distinct Boolean vectors, so no three sum to zero. This removes the shortest possible building blocks without requiring a large parameter search.",
    "compute": "Use 27 states (u,v,w) of pending coordinate residues. For a subset J of the four masks, put cᵢ=#{B∈J:i∈B}. Matrix M_b permits the transition to (v+c₁,w+c₂,c₃) modulo 3 when u+c₀+b=0 mod 3, weighted by z^|J|. The exact indexed count is [z^(2r+1)](tr(M₀ʳ)+z tr(M₁ᵈ M₀^(r−d))).",
    "progress_signal": "A zero coefficient certifies failure at length 4r+1, since D=2r+1=3k. For an all-ranks exclusion, compute the semilinear sets of the two phase lengths and selected degree; positive coefficients at small ranks alone do not suffice."
  },
  {
    "idea": "Test two maximal atoms joined by a twisted cycle in C_pʳ, starting with p=5, r=7 and the four nonzero scalars c. In general take r=mp+2, fᵢ=c(eᵢ+eᵢ₊₁) for i<r and fᵣ=c(eᵣ+2e₁).",
    "why": "Only one scalar is searched per prime and rank. Each basis contributes p−1 copies of each vector and one copy of its basis sum. Each resulting atom has length D=r(p−1)+1, while the target is D+1 and the full sequence has exactly 2D terms.",
    "compute": "Fix marker flags h,j for the standard and twisted bases. For consecutive twisted multiplicities u,v∈{0,…,p−1}, the standard multiplicity is x=[−c(v+du)−h−c(1+d)j] mod p, least residue, with d=2 at the seam and 1 elsewhere. Give M_d[u,v] weight binom(p−1,x)binom(p−1,v)z^(x+v). Extract [z^(D+1)]Σₕ,ⱼ z^(h+j)tr(M₂ M₁^(r−1)), rebuilding the matrices for each flag pair.",
    "progress_signal": "The first test is N₃₀ at length 58. A zero coefficient is decisive; for fixed p,c the supported walk lengths and degrees are effectively semilinear, so surviving templates can also be decided for all m."
  },
  {
    "idea": "Deform the one-term-short ternary inverse pairs with adjacent-coordinate tiles. In C₃ʳ take r=3h+1, h≥2, 3∤(2h+1), and arrange four-term tiles as (ABC)ʰE on a cycle. Tile X has four indexed terms aⱼeᵢ+bⱼeᵢ₊₁ and a marker coordinate c_X; append the single marker assembled from these coordinates.",
    "why": "The undeformed bulk misses the odd target D=2r+1 but always admits a repair using the marker. The two failure conditions can be tested separately with just three states, making local changes to the inverse-pair tiles cheap to evaluate.",
    "compute": "For ε=0,1, let M_X(ε)[u,v] sum z^|J| over indexed tile subsets with u+Σⱼ∈J aⱼ=−εc_X and Σⱼ∈J bⱼ=v in F₃. The exact N_D is the sum over ε of [z^(D−ε)]tr((M_A M_B M_C)ʰ M_E), with matrices for that ε.",
    "progress_signal": "Retain a template only if the unmarked coefficient vanishes; test the marked coefficient independently. Both zero at the same h certify failure at length 2D−1. For a fixed template, walk-length and degree feasibility decides all h."
  },
  {
    "idea": "Search the two sparse extensions of a five-pair parity obstruction in C_q⁵, q=2ᵃ≥8. Both start five terms short and need N₅q=0 at length 10q−5.",
    "why": "Five saturated complementary pairs can exclude every odd multiple-of-q length. The two proposals differ in how they add capacity, so keep both supports but use the same cheap strategy: fix the coordinate carries and recover the paired counts from intervals.",
    "compute": "First support: eᵢ and 1−eᵢ with capacities Aᵢ,Bᵢ<q, plus v=e₁+e₂ and w=e₃+e₄ with capacities C,E<q. For coordinate totals qhᵢ, hᵢ=0,…,5, guess the total Y of complements and the count z of v. The w count is t=q(Σhᵢ−5)−3Y−z. Put dᵢ=qhᵢ−Y−zvᵢ−twᵢ. Require the extra counts in bounds and complement counts in [max(0,−dᵢ),min(Bᵢ,Aᵢ−dᵢ)] totaling Y. Second support: use (vᵢ,0),(1−vᵢ,1) for vᵢ=e₁,e₂,e₃,e₄,1,0,e₁+e₂ in four coordinates. Fix upper count jq and coordinate totals qh; solve Σdᵢ=(5−2j)q and Σdᵢvᵢ=q(h−j1). The same intervals must total jq. Only d₆,d₇ are free once carries are fixed.",
    "progress_signal": "For either support, require capacities totaling 10q−5 and rejection of every carry profile. Each interval must be nonempty and its lower and upper sums must bracket the required total; this makes rejection an exact zero certificate."
  },
  {
    "idea": "Search two-weight signed circuits in C_pʳ, p≥5, r=mp+1. Split axes into two nonempty classes with weights 1 and λ∈{2,…,p−2}; use classwise capacities Aⱼ,Bⱼ for ±eᵢ and C,E for ±v, where v has the specified coordinate weights.",
    "why": "The balanced signed basis misses the odd target D by parity at length 2D−2. Diagonal terms can gain the missing term, and only their net signed count couples the axes. Skip m=1: there D=p², and lifting to G⊕C_(p²) forces a D-term zero sum at 2D−1. Start instead at p=5,m=2.",
    "compute": "Use capacities in [0,2p−2] totaling 2D−1 with class sizes counted, C+E≥2, and min(Aⱼ,Bⱼ)<p−1 in at least one class. For each net diagonal count t∈[−E,C], form Lⱼ(t)={a+b:0≤a≤Aⱼ,0≤b≤Bⱼ,a−b=−wⱼt mod p}. Take its class-size-fold integer sumset. Add the two class sumsets and the diagonal lengths {2b+t:max(0,−t)≤b≤min(E,C−t)}.",
    "progress_signal": "D absent for every t is exactly N_D=0, since every sumset choice is realizable on independent axes. Boolean sumsets suffice; no indexed binomial counts need to be evaluated."
  },
  {
    "idea": "Test binary four-space blocks with cyclic labels in C₂^(4n)⊕C_n, n=2ᵃ≥4. Replace four private pairs (eᵢ,0),(eᵢ,1) by the 15 terms (x,aₓ), x∈F₂⁴ nonzero, repeating the block t times. Append u zeros and v copies of (0,1), with 7t+u+v=2n−1 and 0≤u,v<n.",
    "why": "Private pairs preserve the residue twice the cyclic sum minus the selected length modulo 2n. The pair-and-padding construction misses the required residue one term short. For the full construction the entire block effect fits in a sumset of just 2n residues.",
    "compute": "From the 2048 XOR-zero subsets I of one block compute A={Σₓ∈I(2aₓ−1) mod 2n}. Form the t-fold sumset tA by cyclic Boolean convolution. Test tA∩[n−v,n+u] modulo 2n. A hit can always be completed to length 5n: the block-and-padding length is then even and less than 5n, and the 4n−4t remaining private pairs suffice.",
    "progress_signal": "Disjointness gives N₅ₙ=0 at length 10n−1, with D=5n. The smallest screen has n=4,t=1,u=v=0 and asks only whether 4 is missing from A."
  },
  {
    "idea": "Search tagged supports in C_q³⊕C₂², q=2ᵃ≥8, starting with the seven-type sparse support before the 32-type Boolean support. Both need N₃q=0 at length 6q−1.",
    "why": "At most five odd multiplicities leave at least 3q−3 identical-term pairs; the rank-three bound in C_(q/2)³ then supplies a target selection. Seven odd entries are the first case not eliminated this way. The sparse template has just three free selection counts.",
    "compute": "Sparse support: use 0, the three untagged eᵢ, and (2Aeᵢ,tᵢ) with the three distinct nonzero binary tags; take Ae₁=e₁+2e₂, Ae₂=e₂+2e₃, Ae₃=e₃−2e₁. Capacities c,uᵢ,vᵢ are odd and below q. For 0≤yᵢ≤vᵢ of common parity, set x=[−2Ay] mod q coordinatewise and z=3q−Σ(xᵢ+yᵢ). A hit is exactly x≤u and 0≤z≤c. Broader support: for (v,w)∈{0,1}³×F₂² with capacities m, test 0≤x≤m, Σx=3q, Σxv=qh and Σxw=0 mod 2 for h∈{0,1,2,3}³.",
    "progress_signal": "At q=8 the sparse search begins with permutations of capacities (5,7,7,7,7,7,7). Failure of every parity-compatible triple, or of all 64 carry systems for a Boolean template with at least seven odd entries, is an exact certificate."
  },
  {
    "idea": "Test nine heavy Boolean vertices in C_q⁴, q=2ᵃ≥8, at k=5 rather than the onset k=4. Use q−1 copies of each vertex of a nine-set H⊂{0,1}⁴ and five indexed extras outside H.",
    "why": "A later failure still refutes the conjecture. This support enforces a necessary obstruction: it has no q-term zero sum, because q Boolean vertices summing to zero must be identical. A removable q-block would leave enough terms to force a 4q-block by lifting to G⊕C_(4q).",
    "compute": "Write b(J)=Σᵤ∈J(1,u). Initialize reachable states with b(J) for all subsets of the extras. For exactly a rounds allow c→(c+b(B))/2 for B⊆H whenever the numerator is coordinatewise even. These are the binary digits of the heavy multiplicities. A final state with first coordinate 5 is exactly a 5q-term zero sum. First screen H alone at q=8: any heavy-only hit doubles to a hit at every larger exponent, independently of the extras.",
    "progress_signal": "No terminal state of first coordinate 5 certifies N₅q=0 at length 9q−4. For fixed H and extras, repetition of a reachable-state set determines the remaining exponents exactly."
  },
  {
    "idea": "Test two ternary cube blocks joined by one marker in C_q⁷, q=3ᵃ≥9. Take Boolean-cube sequences A,B in C_q³ of length 7q−4 each, embed them as (v,0,0) and (0,v,1), and append (u,w,h) with 2≤h<q.",
    "why": "The unmarked obstruction is achievable: 4q−1 zeros and q−1 copies of each basis vector in each block rule out all unmarked 7q-selections. That example is repaired by the marker, so the useful search is specifically for holes at complementary marked lengths.",
    "compute": "Let M(C,t,y) mean that some t indexed terms of C sum to y. Reject a candidate if M(A,jq,0) and M(B,(7−j)q,0) both hold for any j=0,…,7. For survivors test M(A,jq+h−1,−u) and M(B,(7−j)q−h,−w) for j=0,…,6. Compute each membership by enumerating the three coordinate lifts in [0,t] and solving the eight bounded cube-multiplicity equations for length and coordinate totals.",
    "progress_signal": "For a single explicit pair of capacity vectors and marker, all eight unmarked conjunctions and all seven marked conjunctions false certify N₇q=0 at length 14q−7. Passing only the unmarked screen is not a counterexample."
  }
]
