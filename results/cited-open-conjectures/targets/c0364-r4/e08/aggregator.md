[
  {
    "idea": "Screen disconnected two-box Pieri components for a seventh doubled tableau.",
    "why": "This is the cheapest first screen: a vertical domino needs at most 28 base LR counts and can certify failure without a doubled enumeration. No proposal is a certified counterexample; the reported evidence favors KTT but does not prove it. Throughout, skip final candidates of rank ≤7 and rank-eight candidates on proper Horn equalities, with minimum spread <3 or maximum spread <6, or in identified completed shards or shapes.",
    "compute": "Pack straight blocks A,C,B in successive rows: each block's inner offset is the sum of the widths of the blocks below it. This defines λ and ν; take μ=τ of the total block size. Use block lengths (3,2,3) for C=(1,1) or (3,1,4) for C=(2), starting with A₁,B₁≤8. Enumerate every Pieri removal z of type C from τ; require exactly three counts c(A,B;τ−z)=1 and all others zero. For the domino, seek two successful disjoint row pairs on four distinct τ-parts. For the row, seek four removable corners with the successful removals exactly the three pairs among the first three corners; test c(2A,2B;2τ−Σeᵢ)>0, summing over all four corners.",
    "progress_signal": "In either shortcut the three base channels give six distinct doubled sums. The domino adds a second filling at one sum, with reading words 1122 and 1212; the row adds a channel using the fourth corner. Save the base removal table and the extra filling or channel: H(1)=3 and H(2)≥7. If neither shortcut fires, the exact doubled channel sum remains available."
  },
  {
    "idea": "Plant a half-integral ballot obstruction in the first three rows and vary only the tail.",
    "why": "One linear inequality separates the proposed witness from every integral base tableau, independently of the last five rows. This preserves the useful obstruction from the six-tableau example without preserving its base count.",
    "compute": "Use row lengths (t,t,1,r₄,…,r₈), starting with 2≤t≤6 and 1≤rᵢ≤4. Set λ₈=0, take clipped gaps gᵢ=λᵢ−λᵢ₊₁ between max(0,rᵢ₊₁−rᵢ) and rᵢ₊₁, with g₁≥1 and g₂=1, and set ν=λ+r. Group base LR tableaux by content μ. For groups of exactly three noncollinear arrays, let x count row-two ones and z row-three twos. Ballot gives 2x≥z; integrality and z≤1 imply x≥z at base. First try the doubled prefix 1^(2t), 1·2^(2t−1), 2². If needed, maximize z−x over the rational LR fiber.",
    "progress_signal": "A valid doubled completion has (x,z)=(1,2), so it is distinct from all six pair sums. More generally, a rational witness with z>x and denominator D gives H(D)≥binom(D+2,2)+1. Retain the exhaustive base group, boundary and witness."
  },
  {
    "idea": "Plant a denominator-three rectangular prefix to test scale three directly.",
    "why": "This targets a failure that a doubled search could miss. The separator is known in advance, and only four rows of the tripled tableau need to be searched.",
    "compute": "Set r₁=⋯=r₄=2, choose r₅,…,r₈ in 1,…,6, and use g₁=g₂=g₃=1 with the remaining gaps clipped as above. Keep contents with exactly three noncollinear base tableaux. At scale three prescribe rows 1⁶, 1²2⁴, 2⁴3², 3⁶ and enumerate completions with remaining content 3μ−(8,8,8).",
    "progress_signal": "For prefix content π, L=π₁−π₃+Σⱼ≥₄πⱼ is nonnegative and vanishes only on a three-row rectangle. No base prefix of size eight has L=0. One completion of the prescribed prefix therefore lies outside all ten triple sums and certifies H(3)≥11."
  },
  {
    "idea": "Test the central tripled channel for a hook or two isolated cells.",
    "why": "After an exhaustive base filter, one channel multiplicity can certify failure. The two-cell version must retain the intermediate chain label: counting only its first partition would lose distinct base contributions.",
    "compute": "Pack three-row blocks A,B followed by either (2,1) or two separate (1) blocks using the offsets above. For the hook, sum c(A,B;ρ)c(ρ,(2,1);τ) over ρ. For separate cells, use labels (ρ,η) for chains ρ⊂η⊂τ adding one cell twice, weighted by c(A,B;ρ). Require exactly three noncollinear labels of weight one and no other positive labels. At scale three test the sum of the three labels. Compute the hook factor for (6,3) by subtracting horizontal-strip chain counts of sizes (7,2) from those of sizes (6,3). For separate cells the strips now have size three; test c(3A,3B;ρ₁+ρ₂+ρ₃).",
    "progress_signal": "The ten threefold label sums are distinct and positive by addition. A central weight ≥2, together with the base channel table, certifies H(3)≥11 without enumerating the tripled fiber."
  },
  {
    "idea": "Find minimal Pieri supports opening two one-sided directions at the rank-eight linear seed.",
    "why": "This targets the collinear mechanism the log leaves open. Tight rhombi at a sum are exactly those tight in every summand, so unit multiplicities suffice; searching larger coefficients first only increases cost.",
    "compute": "At S=((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3)), recover the three hives A−U,A,A+U. For each column-Pieri triple G(p,q,j)=((1^p),(1^q),(2^j,1^(p+q−2j))) fitting eight rows, compute its unique hive. Intersect tight-rhombus sets at A and the chosen generator hives; compute the span dimension of the cone of zero-boundary directions obeying those inequalities. Start with singletons and pairs, then inclusion-minimal supports reaching dimension ≥3. Add each generator once and exhaust the base fiber. A fourth hive prunes every superset.",
    "progress_signal": "Exactly three base hives plus two feasible rational directions independent modulo U give four affinely independent rational hives by small rational steps. If q clears their denominators, take k=3q²: their distinct k-fold sums give H(kq)≥binom(k+3,3)>binom(kq+2,2). No reversible transverse direction is required."
  },
  {
    "idea": "Test whole transposed Pieri families for seven doubled hives with one integer feasibility problem per support.",
    "why": "Conjugation preserves the base coefficient but changes horizontal stretching into row repetition. The solve is in rank fourteen, but it covers unbounded translation parameters rather than testing a box.",
    "compute": "Take B=((5,3,3,1),(5,3,2,1),(9,4,4,3,3)) and supports {(3,4,2),(6,6,5)} and {(3,5,3),(6,6,5)}. Let R repeat each row twice and W be the sum of the unique hives for the repeated generators RG(p,q,j)=G(2p,2q,2j). Seek seven distinct normalized integral arrays X of boundary RB, imposing nonnegative slack only on rhombi tight at W. For a solution choose t as the maximum of 1 and ceil(−sᵣ(X)/sᵣ(W)) over all seven arrays and positive-slack rhombi. Transpose B+tΣG componentwise and recount its base tableaux.",
    "progress_signal": "The seven arrays X+tW and an exhaustive base count of three certify H(2)≥7 at an explicit t. Infeasibility excludes this doubled obstruction for the whole support, including unequal positive multiplicities: any hit persists after adding generators until both multiplicities are equal. It does not exclude failures at later scales."
  },
  {
    "idea": "Reconstruct actual row gaps from chosen tableaux instead of enumerating formal slack vectors.",
    "why": "This is broader but costlier than a planted prefix. A minimum-gap test prunes doubled witnesses; maximal-gap tests can exclude every scale for a fixed base triple and row margins.",
    "compute": "Start with row-length permutations of (4,4,1,1,1,1,1,1) and contents (6,5,2,1) or (6,5,3). Enumerate ballot arrays with the fixed margins. For row lengths d define θᵢ(X)=max(0,dᵢ₊₁−dᵢ,maxⱼ[X(i+1,≤j)−X(i,<j)]); X survives exactly when g≥θ(X). For three noncollinear base arrays and a doubled array Z outside their six sums, take the componentwise maximum of their three θ vectors and ceil(θ(Z)/2). Alternatively enumerate all componentwise maximal clipped gaps retaining exactly that base triple and test containment of the rational fiber in its triangle by exact LP.",
    "progress_signal": "At the minimum gaps, exactly three survivors certify H(2)≥7 with Z; a fourth rules out that witness choice at every enlargement. At maximal gaps, an outside point of denominator D certifies excess at D. Containment at every maximal gap excludes all smaller gaps retaining that triple."
  },
  {
    "idea": "Use signed Pieri translations to preserve a specific doubled witness while cutting its base fiber.",
    "why": "Positive additions alone cannot reduce six base tableaux to three. A subtraction can, but requires fresh boundary and tableau checks; the advantage is a fixed separating functional.",
    "compute": "Pad b=((5,3,2,1),(4,3),(7,5,3,2,1)) to eight rows. Its doubled array Z has row-wise one counts (4,1,0,2,1), all remaining entries twos. Let L count ones in rows two and three. Try Δ=G₁+G₂−G₃ in inner-partition and row-count coordinates, then three positive generators minus one. Require a valid partition boundary, exactly three noncollinear base arrays there, L≥1+L(Δ) on each, and a valid doubled tableau Z+2Δ.",
    "progress_signal": "The translated witness has L=1+2L(Δ), strictly below every pair sum. Save the generators, actual boundary, exhaustive base list and witness to certify H(2)≥7."
  },
  {
    "idea": "Join two multiplicity-two fibers whose integral segments have the same primitive displacement.",
    "why": "This searches beyond one fixed collinear seed. Matching displacements makes the two middle endpoint sums coincide, so addition forces only three base hives. The main cost is generating and matching the summand catalog.",
    "compute": "Enumerate normalized rank-eight coefficient-two boundaries of maximum spread ≤4. Group endpoint pairs X,X+U by consistently oriented U. For a match with Y,Y+U, form W=X+Y+U. Intersect the tight rhombi at the two segment midpoints and compute the span dimension of the resulting one-sided cone at W. For dimension ≥3, exhaust the integral fiber of the summed boundary rather than assuming the three endpoint sums are its only hives.",
    "progress_signal": "A summed boundary with exactly three integral hives and two rational feasible directions independent modulo U gives the same four-hive certificate and explicit violating scale as the minimal-support test. A sixth doubled hive alone is not a hit."
  }
]
