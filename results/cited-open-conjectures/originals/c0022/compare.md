{
  "found": true,
  "label": "Conjecture 1.6",
  "original_statement": "Conjecture 1.6. Let \\(G\\) be a distance-regular graph of diameter \\(d\\) with eigenvalues \\(\\theta_0>\\theta_1>\\ldots>\\theta_d\\). If \\((w_0(\\theta_1),w_1(\\theta_1),\\ldots,w_d(\\theta_1))\\) is the cosine sequence of \\(\\theta_1\\), then\n\\[\\min_{1\\le r\\le d}\\left\\{\\frac{1-w_r(\\theta_1)}{r^2}\\right\\}=\\min_{r=d-1,d}\\left\\{\\frac{1-w_r(\\theta_1)}{r^2}\\right\\}.\\]\nThe minimum occurs at \\(r=d\\) unless \\(G\\) is antipodal.",
  "hypotheses": [
    "Any connected graph \\(G=(V,E)\\) can be regarded as a finite metric space with point set \\(V\\), where the distance between any two vertices equals the length of the shortest path between them.",
    "A connected graph is distance-regular if it is regular of valency \\(k\\), and if for any two vertices \\(x,y\\) at distance \\(i\\), there are precisely \\(c_i\\) neighbors of \\(y\\) at distance \\(i-1\\) from \\(x\\) and precisely \\(b_i\\) neighbors at distance \\(i+1\\) from \\(x\\) [3, p. 126]. The set \\(\\{b_0,b_1,\\ldots,b_{d-1};c_1,c_2,\\ldots,c_d\\}\\) is called the intersection array of the distance-regular graph.",
    "The adjacency matrix of a distance-regular graph \\(G\\) has precisely \\(d+1\\) distinct eigenvalues \\(\\theta_0>\\theta_1>\\ldots>\\theta_d\\). Further, there exist univariate polynomials \\(v_i\\) of degree \\(i\\) such that \\(v_i(\\theta_j)\\) is an eigenvalue of the distance-\\(i\\)-graph of \\(G\\) (and any eigenvalue of the distance-\\(i\\)-graph can be obtained that way). Denote \\(w_i(\\theta_j)=\\frac{v_i(\\theta_j)}{v_i(\\theta_0)}\\). The sequence \\((w_0(\\theta_j),\\ldots,w_d(\\theta_j))\\) is called the standard sequence of \\(G\\) corresponding to the eigenvalue \\(\\theta_j\\) in [3, p. 128] and has the name the r-cosine sequence with respect to \\(\\theta_j\\) in [6, p. 263] (see Section 2, [3, Chapter 4] and [6, Chapter 13] for a more details).",
    "Let \\(G\\) be a distance-regular graph with \\(n\\) vertices and diameter \\(d\\). Consider the graph representation of \\(G\\) on the eigenspace corresponding to an eigenvalue \\(\\theta\\) (see [6, §13] for definitions). For us, usually \\(\\theta=\\theta_1\\). Suppose \\(\\theta\\) has multiplicity \\(m\\). Let \\(U_\\theta\\) be a \\(n\\times m\\) matrix with columns forming an orthonormal basis for the eigenspace associated with \\(\\theta\\). Denote by \\(u_\\theta(i)\\in\\mathbb R^m\\) the \\(i\\)-th row of \\(U_\\theta\\). Note that the Euclidean inner product \\((u_\\theta(i),u_\\theta(i))\\) does not depend on the vertex \\(i\\) (see [6, p. 262]). If \\(i\\) and \\(j\\) are vertices in \\(G\\) at distance \\(r\\), then the \\(r\\)-th cosine \\(w_r(\\theta)\\) may be defined as:\n\\[w_r(\\theta)=\\frac{(u_\\theta(i),u_\\theta(j))}{(u_\\theta(i),u_\\theta(i))}.\\]",
    "A distance-regular graph is antipodal whenever \\(b_i=c_{d-i}\\) for all \\(i=0,1,\\ldots,d\\), except possibly \\(i=\\lfloor d/2\\rfloor\\). If \\(G\\) is antipodal, then by definition, the distance-\\(d\\) graph \\(G_d\\) is a disjoint union of cliques.",
    "More formally, let \\(\\|\\cdot\\|\\) denote the norm of the standard inner product on \\(\\mathbb R^n\\), that is \\(\\|x\\|=\\sqrt{x_1^2+\\ldots+x_n^2}\\). Let \\((X,d)\\) be a finite metric space with \\(n\\) elements. For an embedding \\(\\rho:X\\to\\mathbb R^n\\) define, as in [9], the following quantities:\n• \\(\\operatorname{expansion}(\\rho):=\\sup_{x,y\\in X}\\frac{\\|\\rho(x)-\\rho(y)\\|}{d(x,y)}\\),\n• \\(\\operatorname{contraction}(\\rho):=\\sup_{x,y\\in X}\\frac{d(x,y)}{\\|\\rho(x)-\\rho(y)\\|}\\),\n• \\(\\operatorname{distortion}(\\rho):=\\operatorname{expansion}(\\rho)\\cdot\\operatorname{contraction}(\\rho)\\).\nLet \\(c_2(X,d)\\) denote the least distortion for which \\((X,d)\\) can be embedded into \\(\\mathbb R^n\\). We say that an embedding of \\((X,d)\\) is optimal if it has distortion \\(c_2(X,d)\\).",
    "We denote the least distortion of this finite metric space by \\(c_2(G)\\). In this paper, all embeddings are faithful, that is \\(\\|\\rho(x)-\\rho(y)\\|\\) only depends on \\(d(x,y)\\), not the choice of \\(x\\) or \\(y\\). Vallentin showed that this is no restriction in case of distance-regular graphs (see [13, Lemma 3.2])."
  ],
  "differences": [
    {
      "what": "(A) omits the requirement that distance d attain the extremum whenever the graph is not antipodal.",
      "matters": false,
      "why": "The omission weakens the claim. If neither endpoint attains the maximum, both versions fail. In the reverse direction, a nonantipodal graph where d−1 attains the maximum but d does not would refute only the original. Neither version requires uniqueness, and the original does not require d−1 to win on an antipodal graph."
    },
    {
      "what": "(A)'s equation (2) identifies the value of the maximum with c₂(Γ)². Conjecture 1.6 concerns only the location of a cosine-sequence extremum.",
      "matters": true,
      "why": "A counterexample to the value identity alone need not refute 1.6: the θ₁-eigenspace embedding could have its worst contraction at the conjectured distance while another embedding has smaller distortion. In (B) the maximum gives the squared distortion of that particular embedding; Conjecture 1.7 would imply its optimality. Conjecture 1.5, not 1.6, states the endpoint formula for least distortion."
    },
    {
      "what": "(A) maximizes a normalized reciprocal instead of minimizing (1−wᵣ(θ₁))/r².",
      "matters": false,
      "why": "At each positive distance the quantities 1−uᵢ(θ₁) are positive, as seen from the injective θ₁ embedding. The score in (A) is the positive constant 1−u₁(θ₁) divided by the original score. This exchanges minima with maxima and preserves all ties."
    },
    {
      "what": "(A) searches only distances i>d/2; Conjecture 1.6 starts at r=1.",
      "matters": false,
      "why": "Corollary 2.2 of (B) proves that the global minimum is attained in the range starting at ⌈(d+1)/2⌉ = ⌊d/2⌋+1. The restriction therefore preserves the extremal value; it need not preserve every tied index."
    },
    {
      "what": "(A) writes Γ, i and uᵢ where (B) writes G, r and wᵣ, and defines the distance polynomials by the matrix identity Aᵢ=vᵢ(A₁).",
      "matters": false,
      "why": "Both use the second-largest adjacency eigenvalue, in decreasing numerical order. Since θ₀=k and vᵢ(k)=kᵢ, their normalized cosines agree, including u₀(θⱼ)=1 and u₁(θⱼ)=θⱼ/k."
    },
    {
      "what": "(A) explicitly says finite, simple, undirected and connected, and defines distance-regularity by three neighbor counts. (B) uses the ordinary finite graph setting and specifies connectedness, regular valency and two counts.",
      "matters": false,
      "why": "These describe the same graphs: at i=0 the counts in (A) force constant valency k, and the middle count in (B) is k−bᵢ−cᵢ. The conjecture imposes no genericity, classical-parameter or antipodality hypothesis on the class of graphs."
    },
    {
      "what": "(A) explicitly requires at least two vertices and d≥1. (B) needs θ₁ but prints r=d−1,d without a qualification for d=1.",
      "matters": false,
      "why": "The use of θ₁ already excludes the one-vertex graph. At d=1 the printed d−1 term would be 0/0, not a competing value. Among the stated positive distances only d=1 exists, so it cannot furnish a counterexample to the location claim."
    },
    {
      "what": "(A) takes an infimum over injective maps into arbitrary finite-dimensional Euclidean spaces and maxima over distinct pairs. (B) speaks of least distortion in ℝⁿ, writes suprema, and adopts a faithful-embedding convention.",
      "matters": false,
      "why": "An n-point image has affine dimension at most n−1; on the finite set of distinct pairs the suprema are maxima. Distinctness is implicit in (B)'s ratios. Faithfulness does not change least distortion for distance-regular graphs, and none of these optimization conventions is a hypothesis of the spectral claim in 1.6."
    }
  ],
  "corrected_statement": "Let Γ be a finite connected distance-regular graph of diameter d≥1, and let u₀(θ₁),…,u_d(θ₁) be the cosine sequence for its second-largest adjacency eigenvalue. For 1≤i≤d put Mᵢ=i²(1−u₁(θ₁))/(1−uᵢ(θ₁)). Then max_{1≤i≤d} Mᵢ = max_{i∈{d−1,d}, i≥1} Mᵢ. If Γ is not antipodal, M_d = max_{1≤i≤d} Mᵢ."
}
