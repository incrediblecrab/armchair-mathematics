[
  {
    "idea": "Split Cayley generalized hexagons H(q), for every prime power q ≥ 2.",
    "why": "The cheapest nontrivial endpoint test: diameter 6 leaves exactly one interior challenger, distance 4.",
    "compute": "The intersection array {q+1,q,q,q,q,q;1,1,1,1,1,q+1} gives θ₁=√(3q). Starting from u₀=1 and u₁=θ₁/(q+1), the recurrence q uᵢ₊₁=θ₁uᵢ−uᵢ₋₁ gives u₄=(q−2)/(q²(q+1)), u₅=−θ₁/(q³(q+1)), and u₆=−1/q³.",
    "progress_signal": "Cancel the common positive factor 1−u₁. Then 16/(1−u₄) ≤ 64/3 and 25/(1−u₅) < 25, whereas 36/(1−u₆) ≥ 32. Distance 6 wins. No supplied proposal yields a counterexample; the family certificates support the conjecture but do not prove it in general."
  },
  {
    "idea": "Bipartite doubles of odd graphs KG(2m+1,m), m ≥ 2: equivalently, inclusion graphs on the m- and (m+1)-subsets.",
    "why": "An interior odd distance gets a genuine score increase relative to the even-distance trend. One exact bound handles every diameter d=2m+1.",
    "compute": "Doubling the Kneser spectrum gives k=m+1 and θ₁=m. With cᵢ=⌈i/2⌉, aᵢ=0 and bᵢ=k−cᵢ, the cosine recurrence gives the score Rᵢ=(d−1)i²/(di−εᵢ), where εᵢ=i mod 2.",
    "progress_signal": "Since εᵢ≤i, every i<d has Rᵢ≤i≤d−1. But R_d=d²/(d+1)=d−1+1/(d+1), so even the parity advantage cannot produce a tie."
  },
  {
    "idea": "Odd graphs KG(2d+1,d), d ≥ 2, including their description as antipodal quotients of doubled odd graphs.",
    "why": "Unlike the double, the quotient alternates between two branches of intersection sizes. Comparing successive cosine increments resolves both branches at once.",
    "compute": "The Kneser spectrum gives k=d+1 and θ₁=d−1. Put Sᵢ=(1−uᵢ)/(1−u₁). Using cᵢ=⌈i/2⌉ and bᵢ=k−cᵢ for i<d, the recurrence gives Sᵢ−Sᵢ₋₁=(d+1−i)/d for odd i and (d+1−i)/(d−1) for even i.",
    "progress_signal": "The increments are positive and nonincreasing, so their average Sᵢ/i is nonincreasing. The score i/(Sᵢ/i) therefore increases strictly up to d."
  },
  {
    "idea": "Doubled Grassmann graphs: inclusion between the r- and (r+1)-subspaces of F_q^(2r+1), for r ≥ 2 and prime powers q.",
    "why": "The two parity branches have different cosine formulas throughout an unbounded range of diameters. This is a stronger parity test, at higher algebraic cost.",
    "compute": "Write [h]=(q^h−1)/(q−1), s=√q, z=q^(−r), and Sᵢ=(1−uᵢ)/(1−u₁). With k=[r+1], θ₁=s[r], c₂ₜ=[t], c₂ₜ₊₁=[t+1] and bᵢ=k−cᵢ, the recurrence gives S₂ₜ=(s−z)(1−q^(−t))/((s−1)(1−z)) and S₂ₜ₊₁=1+S₂ₜ/s.",
    "progress_signal": "For t≥1, each denominator grows by a factor at most (t+1)/t when t increases by one, less than the squared numerator's growth in either parity. Only 2r and 2r+1 can win. Since S₂ᵣ>1 and S₂ᵣ₊₁−S₂ᵣ=z/s<1/r, their denominator ratio is less than 1+1/r<((2r+1)/(2r))². Distance 2r+1 wins."
  },
  {
    "idea": "Split orthogonal dual polar graphs D_n(q) and their half-spin graphs; use the same halving calculation for Ustimenko graphs, the halves of Hemmeter graphs for odd q.",
    "why": "One parent intersection array tests both the bipartite graph and the effect of halving. The halves have eligible interior distances for n≥10.",
    "compute": "Write [j]=(q^j−1)/(q−1). Both parents have k=[n], cⱼ=[j], bⱼ=k−[j], and eigenvalues λⱼ=[n−j]−[j]. At λ₁ the cosine recurrence gives (1−uⱼ)/(1−u₁)=(1−q^(−j))/(1−q^(−1)). On one part the half adjacency is (A²−kI)/(q+1); its second eigenvalue comes from ±λ₁, and half distance i uses parent cosine u₂ᵢ.",
    "progress_signal": "The normalized denominator is ∑_{h=0}^{i−1}q^(−h) in the parent and ∑_{h=0}^{i−1}q^(−2h) in either half. Dividing by i gives a decreasing mean in both cases, so the score increases strictly to the respective diameter."
  },
  {
    "idea": "Hamming graphs H(d,q) and Johnson graphs J(n,r), 1≤r≤n/2.",
    "why": "These give the cheapest unbounded-diameter baseline: their cosine sequences are affine in distance, so no parameter search is needed.",
    "compute": "For H(d,q), k=d(q−1), θ₁=k−q, and averaging a mean-zero one-coordinate eigenfunction over distance i gives uᵢ=1−qi/k. For J(n,r), k=r(n−r), θ₁=k−n, and bᵢ−cᵢ=(r−i)(n−r−i)−i²=k−ni gives uᵢ=1−ni/k by the cosine recurrence.",
    "progress_signal": "In both families (1−uᵢ)/(1−u₁)=i exactly. The score is i and the unique maximizer is the diameter."
  },
  {
    "idea": "Cycles C_n, n ≥ 3.",
    "why": "A single Fourier-mode comparison covers unbounded diameter, including even cycles whose antipodal layer has only one vertex.",
    "compute": "The first nonconstant mode gives θ₁=2cos(2π/n) and uᵢ=cos(2πi/n). Thus Rᵢ=[i sin(π/n)/sin(πi/n)]², also at the even antipode.",
    "progress_signal": "For x=πi/n in (0,π/2], the derivative of x/sin(x) has numerator sin(x)−x cos(x)=∫₀ˣ t sin(t)dt>0. Hence Rᵢ increases strictly to i=⌊n/2⌋."
  },
  {
    "idea": "Grassmann graphs J_q(n,d), n ≥ 2d ≥ 10, and rectangular bilinear forms graphs on d-by-e matrices, 1≤d≤e.",
    "why": "Two distinct constructions give the same geometric-sum certificate. Once the second eigenspace is identified, the endpoint comparison is identical.",
    "compute": "Write [j]=(q^j−1)/(q−1). For Grassmann graphs, k=q[d][n−d] and θ₁=k−[n]; summing centered line indicators over the lines of a fixed vertex gives the radial eigenfunction gᵢ=[d−i]−[d]²/[n], so uᵢ=gᵢ/g₀. For bilinear forms graphs the rank-j character eigenvalue is λⱼ=(q^(d+e−j)−q^d−q^e+1)/(q−1). These decrease with j, and averaging rank-one characters on a rank-i difference gives uᵢ=λᵢ/λ₀.",
    "progress_signal": "Both calculations give Sᵢ=(1−uᵢ)/(1−u₁)=∑_{h=0}^{i−1}q^(−h). Its mean Sᵢ/i decreases, so the unique maximum is d²(1−q^(−1))/(1−q^(−d)) at distance d."
  },
  {
    "idea": "Screen out diameter d≤4 immediately; balanced complete bipartite graphs K_{m,m}, m≥2, are an explicit check.",
    "why": "There is no admissible interior challenger in (2) at these diameters. In particular, connected noncomplete strongly regular graphs have diameter 2.",
    "compute": "For d≤4, every integer i>d/2 lies in {d−1,d} when restricted to i≤d. For K_{m,m}, θ₁=0 and A₂=J−I−A₁ acts as −I on the zero eigenspace, so u₁=0 and u₂=−1/(m−1).",
    "progress_signal": "The distance-2 score is exactly 4(m−1)/m. More generally, diameter at least 5 is necessary for any counterexample."
  }
]
