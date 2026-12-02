[
  {
    "idea": "Search binary cyclotomic Cayley graphs and their parity doubles, prioritizing the doubles.",
    "why": "No proposal gives a counterexample. The strongest lead is the order-23 subgroup of F_(2^11)*: in its diameter-7 double, distance 6 beats distance 7. The remaining question is whether an earlier distance can beat both.",
    "compute": "Enumerate odd k>1, set m=ord_k(2), and take the order-k subgroup H of F_(2^m)*. Compute p_a=Σ_{h∈H}(−1)^Tr(ah) once per nonzero H-coset. Then θ₁=max |p_a| for the double and max p_a for the base. Run BFS on {0} and the H-cosets, adding a parity bit for the double; the transition count from x into D is |(x+H)∩D|. Require connectivity and constant counts into each target layer within each source layer. Use the resulting intersection array to compute the cosines by c_i u_{i−1}+a_i u_i+b_i u_{i+1}=θ₁u_i, starting at u₀=1, u₁=θ₁/k.",
    "progress_signal": "For k=23 the double gives (R₄,R₅,R₆,R₇)=(77/8,1925/141,63/4,343/23), where R_i=i²(1−u₁)/(1−u_i). A hit requires an explicit k, base or double, intersection array, and i with d/2<i≤d−2 and both exact gaps i²(1−u_j)−j²(1−u_i)>0 for j=d−1,d."
  },
  {
    "idea": "Scan binary cubes with two allowed edge weights 1≤a<b≤n; include {1,r} in the same scan.",
    "why": "This is the cheapest broad search: only n+1 weight states and integer arithmetic. The folded-cube slice {1,n} shows that different Fourier levels can tie for θ₁.",
    "compute": "For source weight h and target weight t, sum C(h,z)C(n−h,w−z) over w∈{a,b}, with z=(h+w−t)/2 and invalid binomials zero. BFS gives weight layers L_i. Reject disconnected cases, d<5, and cases where row sums into a target layer vary within a source layer. Set K_t(s)=[z^t](1−z)^s(1+z)^(n−s). Choose s≥1 maximizing K_a(s)+K_b(s); put P_i=Σ_{t∈L_i}K_t(s) and k_i=Σ_{t∈L_i}C(n,t).",
    "progress_signal": "Report (n,a,b,i) only if it passes the layer test and both integers i²k_i(k_j−P_j)−j²k_j(k_i−P_i) are positive for j=d−1,d. This compares the actual distance layers, not individual Hamming weights."
  },
  {
    "idea": "Scan bipartite doubles of single Johnson relations on r-subsets of an n-set, n≥2r, with edge exchange size 1≤s≤r.",
    "why": "The doubled Odd graphs at (n,s)=(2r+1,r) guarantee unbounded admissible diameter. Other relations can merge layers or lift a negative base eigenvalue to θ₁. Only 2(r+1) states are needed.",
    "compute": "Form P[j,h]=Σ_t(−1)^t C(j,t)C(r−j,h−t)C(n−r−j,h−t) and B=P⁻¹diag(P[:,s])P. Run BFS using B between opposite sheets. Require connectivity and constant row sums into each distance layer. Choose (ε,j) maximizing εP[j,s] for ε=±1, excluding the trivial pair (+1,0). If L_i lists the Johnson layers at new distance i, then u_i=ε^i Σ_{h∈L_i}P[j,h]/Σ_{h∈L_i}P[0,h].",
    "progress_signal": "A retained (n,r,s) of diameter at least 5 is eligible, not a hit. Report it as a counterexample only with an interior i and two strictly positive endpoint gaps after clearing denominators."
  },
  {
    "idea": "Test odd-distance relations of the doubled Grassmann incidence graph on r- and (r+1)-subspaces of F_q^(2r+1).",
    "why": "Incidence gives a diameter-(2r+1) control. Replacing incidence by parent distance s=2t+1 changes both the metric and potentially θ₁. The search uses only 2r+2 states, but comparisons can involve √q.",
    "compute": "Write [j]=(q^j−1)/(q−1). Form the parent layer matrix T with c_h=[ceil(h/2)], b_h=[r+1]−c_h and zero diagonal. Generate v₀=1, v₁=x by c_{h+1}v_{h+1}=xv_h−b_{h−1}v_{h−1}. Run the connectivity and constant-layer-sum tests on v_s(T). For passing layers L_i set P_i=Σ_{h∈L_i}v_h. Choose x∈spec(T) giving the second-largest distinct v_s(x); then u_i=P_i(x)/P_i([r+1]).",
    "progress_signal": "Report (q,r,t,i), the certified layers, and both strict endpoint inequalities. For fixed r,t the comparisons can also be made symbolically in √q."
  },
  {
    "idea": "Exclude diameter at most 4 immediately; use doubles of triangle-free strongly regular graphs as a diameter-5 endpoint control.",
    "why": "For d≤4 there is no integer d/2<i≤d−2, so no strongly regular graph itself can falsify the statement. In the proposed doubles, distance 3 is the sole interior competitor.",
    "compute": "For base parameters (v,k,0,μ), 0<μ<k, put t=(μ+√(μ²+4(k−μ)))/2, a=t/k and b=μ(t−1)/(k(k−1)). The double has cosines (1,a,b,−b,−a,−1). After canceling 1−a, the three scores are 9/(1+b), 16/(1+a), 25/2.",
    "progress_signal": "Distance 3 loses since 9/(1+b)<9<25/2. Distance 4 wins exactly when 25t<7k, and ties distance 5 at equality. No parameter scan is needed."
  },
  {
    "idea": "Group Hamming, ordinary Johnson, Grassmann, symplectic and hyperbolic dual polar, and half-spin graphs by their normalized cosine differences.",
    "why": "One monotonicity check rules out all these families exactly, including their unbounded-diameter members.",
    "compute": "Put S_i=(1−u_i)/(1−u₁). The θ₁ cosine sequences give S_i=Σ_{h=0}^{i−1}ρ^h, with ρ=1 for Hamming and ordinary Johnson graphs, ρ=q⁻¹ for Grassmann and the two dual polar families, and ρ=q⁻² for half-spin graphs. The last case takes the hyperbolic parent cosines at even distances and normalizes at parent distance two.",
    "progress_signal": "S_i/i is positive and nonincreasing, so R_i=i/(S_i/i) strictly increases. The unique maximizer is d in every case."
  },
  {
    "idea": "Merge folded Johnson graphs FJ(2m,m) and halved folded 2m-cubes as a single quadratic-score control.",
    "why": "Their constructions differ, but folding removes the linear eigenfunctions and their exact scores coincide at every distance.",
    "compute": "Use the second Johnson level on complementary m-subsets and the weight-two characters on even binary words modulo complement, respectively. Both give S_i=(1−u_i)/(1−u₁)=i(m−i)/(m−1) through d=floor(m/2).",
    "progress_signal": "R_i=i(m−1)/(m−i) strictly increases to R_d. Neither folded family needs enumeration."
  },
  {
    "idea": "Exclude split Cayley generalized hexagon incidence graphs with one uniform comparison.",
    "why": "The diameter is 6, so only distance 4 could falsify the endpoint claim.",
    "compute": "For prime powers q≥2, θ₁=√(3q). The layer recurrence q u_{i+1}=θ₁u_i−u_{i−1} gives u₄=(q−2)/(q²(q+1)), u₅=−θ₁/(q³(q+1)), u₆=−q⁻³. Compare B_i=i²/(1−u_i), omitting the common positive factor 1−u₁.",
    "progress_signal": "B₄<64/3 and B₅<25, while B₆=36/(1+q⁻³)≥32. Distance 6 wins strictly for every q."
  },
  {
    "idea": "Keep ordinary Odd graphs KG(2d+1,d) as a parity-sensitive control distinct from their bipartite doubles.",
    "why": "Even and odd distances correspond to different intersection sizes, but this alternation does not produce an interior maximum.",
    "compute": "Here θ₁=d−1. For S_i=(1−u_i)/(1−u₁), the layer recurrence gives S_{2s+1}−S_{2s}=1−2s/d and S_{2s+2}−S_{2s+1}=1−2s/(d−1) through distance d.",
    "progress_signal": "The interleaved increments are positive and nonincreasing, so S_i/i is nonincreasing and R_i strictly increases. This excludes the quotient graphs without excluding the Johnson-double search."
  }
]
