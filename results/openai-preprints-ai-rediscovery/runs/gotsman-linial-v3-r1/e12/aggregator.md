[
  {
    "idea": "Bound influence by the clique number of the monomial co-occurrence graph.",
    "why": "This has the shortest path to a new Lean theorem. It gives the target bound with C=1 whenever the clique number is at most d², without assuming independent monomials or a low chromatic number.",
    "compute": "Let h_i=x_i sgn(D_i p). Pair the endpoints of each i-edge to prove I_i=E[f h_i], including ties. A Walsh mask S of h_i must contain i and lie in {i}∪N(i). For fixed S, the k(S) eligible indices form a clique. Apply Parseval and Cauchy–Schwarz only over eligible pairs (S,i).",
    "progress_signal": "Prove I(f)² ≤ n Σ_S k(S) f̂(S)² ≤ nω. Retain the first inequality: a large clique matters only to the extent that eligible masks carry Fourier mass."
  },
  {
    "idea": "Reduce the full question to a finite Walsh-tail test for sparse ternary signs.",
    "why": "Unlike a bound for one structural class, this criterion works in both directions. For g=sgn₀(q), ρ=Pr(g≠0)>0 and W_k=Σ_{|S|≥k} ĝ(S)², an unbounded √k W_k/(dρ) would refute P. A uniform bound implies P by shifting off ties and summing the tails.",
    "compute": "Fix a flip mask a, with directed exit probability e and opposition probability o. For L=⌈1/ρ⌉ cascade stages, prove disagreement equals (e+o)[1−(1−ρ−e)^L]/(ρ+e). Average over independent flips of rate 1/(2k), using ρ−E[g(X)g(X⊕a)]=e+2o. Assign coordinates independent signs and uniform labels in 2k buckets to turn the disagreement into influence without raising degree.",
    "progress_signal": "Extract a 2k-bit PTF of influence at least (1−exp(−1))² k W_k/(2ρ). This gives an exact search statistic on block grids via the product Krawtchouk transform; no infinite cascade is needed."
  },
  {
    "idea": "Use one concentration witness for independent block scores, with separate one-block estimates for symmetric polynomials and arbitrarily weighted squares.",
    "why": "Both extensions avoid the logged replacement error for every ordered pair of blocks. The symmetric-polynomial route is cheaper; the weighted-square route tests whether equal loadings can be removed at degree two.",
    "compute": "For U=P(S_m), let w_r be the deleted-sum mass and Q(a) the largest outside-score mass in an interval of length a. Each superlevel set of w is contiguous; its crossing intervals concatenate on at most d monotone runs, with ties handled by (min,max]. Integrate over superlevels to get I_block ≤ Q(a)[md max_r w_r + D/a], where D=Σ_i E|U−Uⁱ| ≤ 2√(md) sd(U). For a weighted square, freeze its largest loading, leaving U=λ(c+Σa_i x_i)². With σ²=Σa_i² and s=|λ|σ(|c|+σ), check Var(U)≥s² and that a threshold at distance h≥s from λc² has both boundary roots at distance at least σ√(h/s)/2 whenever they exist.",
    "progress_signal": "At a=sd(U)/4, certify independent-copy separation with probability at least 1/(4·9^d), targeting O(9^d d√n) for additive symmetric scores. For weighted squares, sum the resulting halfspace tail envelope at scale s; the frozen coordinates jointly cost at most √(number of blocks). Neither result requires comparable block sizes."
  },
  {
    "idea": "Bound quadratic influence locally by diagonal-completion rank, then combine coordinate subsets.",
    "why": "Changing a diagonal changes only the constant on the cube, and freezing outside coordinates turns arbitrary cross-interactions into an affine term. This can handle matrices whose global rank is large and whose principal pieces are simple.",
    "compute": "On a frozen subset J write q=xᵀMx/2+bᵀx+c and D_i=(Mx+b)_i−M_ii x_i. For M_ii≥0 use I_i=2E[1_{q≥0}x_i sgn(D_i)]; for M_ii<0 use the negative identity on {q<0}. Check pointwise that replacing D_i by (Mx+b)_i increases each signed integrand. Bound the two resulting suprema using the VC dimension of signs of b+im(M), at most rank(M)+1.",
    "progress_signal": "Obtain Σ_{i∈J} I_i ≤ C√((rank(M)+1)|J|), uniformly in the frozen values. A first application is xᵀNy+(uᵀx)²−(vᵀy)² with unrestricted N, by using the x and y subsets separately."
  },
  {
    "idea": "Resolve the density endpoint 2^dρ=2 for top masks having exactly two supported points in every fiber.",
    "why": "This targets the first density not covered by the logged junta argument. The two-point hypothesis is checkable and is stronger than density alone; the proof should not assume the latter implies the former.",
    "compute": "Normalize the two signed weights to sum to one. Their coordinate means L_i are affine in the outside bits. For unequal weights, recover the larger-weight endpoint from sgn(L_i), the differing coordinates from |L_i|≠1, and a negative weight from some |L_i|>1. For equal weights, freeze all inputs used by the L_i and choose an anchor with L_a=0. Check that the relative orientations of the other differing coordinates are Boolean second moments of degree at most two.",
    "progress_signal": "Bound B/ρ by O(d√n) on this endpoint class. If k>0 is the maximum number of inputs in one L_i, at most dk inputs occur in their union, while midpoint fibers have probability O(1/√k) by Littlewood–Offord. On the remaining inputs use the degree-two Boolean influence bound."
  },
  {
    "idea": "Remove parity dependencies that come from blockwise sign reversal before estimating square-threshold influence.",
    "why": "This is a low-cost transfer of the logged disjoint-square bound to overlapping input supports. It avoids paying for triangle dependencies among pair products when those dependencies disappear in relative coordinates.",
    "compute": "In each squared sum of parities choose an anchor mask S_b and form R_a=S_a△S_b. Test independence over F₂ of all nonanchor R_a together. If they are independent, multiply each block of relative signs, including its constant anchor, by one fresh fair sign. The latent signs are then independent and the squared scores are unchanged. Telescope each input flip through its affected latent signs.",
    "progress_signal": "Prove I ≤ Σ_a |R_a| I_a(F) ≤ d I(F) when within-block mask distances are at most d. After deleting singleton blocks there are at most 2n latent signs, giving O(d√n) for this class."
  },
  {
    "idea": "Filter sparse cascade candidates by the VC dimension of derivative orientations on active inputs.",
    "why": "This gives a structural exclusion test beyond the near-minimum-support regime. It measures patterns actually realized where q≠0, not the number of live coordinates.",
    "compute": "Pair endpoints to prove B=E[g(X)Σ_i X_i sgn(D_iq(X))] for g=sgn₀(q). On the active event dominate the signed sum by the supremum of its absolute value over active orientation patterns. Combine their VC Rademacher bound with bounded differences conditioned on an event of mass ρ.",
    "progress_signal": "Derive B/ρ ≤ C√(n(r+log(2/ρ))) for active VC dimension r. Since ρ≥2^(−d), a divergent normalized score requires unbounded r/d². As a calibration, check rank-one s×s determinant pencils using D_i det M=v_iᵀadj(M)u_i, including at singular vertices."
  },
  {
    "idea": "Optimize parity substitutions of sparse cascade seeds by integer column counts.",
    "why": "This is a cheap exact counterexample search: the sign table determines the reward for a column, while the polynomial's Walsh support determines its degree cost. A fixed seed is a calibration, not an asymptotic counterexample.",
    "compute": "For every nonzero seed direction v tabulate w(v)=(e_v+o_v)/(ρ+e_v). Choose multiplicities m_v whose used columns span the effective seed space. Maximize Σ_v m_v w(v) subject to Σ_{a·v=1} m_v≤D for each occupied polynomial mask a. For the five-bit seed, quotient global reversal to leave 15 column types and enumerate D=2,3.",
    "progress_signal": "Recover 23/10 for the original substitution before comparing scores divided by D√(Σ_v m_v). The four singleton masks in quotient coordinates imply Σ_v m_v≤4D, so an unbounded family from this method requires growing seeds."
  },
  {
    "idea": "Separate row-norm clipping from operator-norm concentration for logarithmic-stable-rank quadratics.",
    "why": "This could go beyond a fixed number of spikes. The costly step is the crossing estimate, not the concentration inequality; test that interface first.",
    "compute": "Delete the tested coordinate to obtain A. Set V=‖A‖F²>0, h=max_j‖H[j,*]‖₂, τ=‖H‖op and Z=Σ_j ‖A[j,*]‖₂ |(AX)_j|. Check whether clipping with padding 2h gives p_i ≤ C h/√V + C Pr(Z<V/2). First use EZ≥V/√3 and Var(Z)≤2τ²V; only then use convex concentration for the τ√V-Lipschitz function Z.",
    "progress_signal": "Replace the bad-event term by C exp(−cV/τ²) without enlarging the clipping term. With ‖H‖F²=2 and h≤K/√n, this would yield O_K(√n) once stable rank exceeds a sufficiently large multiple of log n."
  },
  {
    "idea": "Freeze many block sums in a single within-block matching while retaining diffuse quadratic energy.",
    "why": "This targets the logged energy loss from handling spikes one at a time. It ranks last because energy survival alone does not control crossings on the resulting leaves.",
    "compute": "Start with even block sizes m_a, zero diagonal blocks and cross-block matrices centered in both indices. For independently matched unnormalized pair differences D, put C=DᵀHD. Verify E‖C‖F²=Σ_{a≠b} m_a m_b‖H_ab‖F²/((m_a−1)(m_b−1)). Fix a matching attaining the mean. For independent opposite-pair indicators σ, check that V=Σ_uv C_uv²σ_uσ_v has mean ‖C‖F²/4 and variance at most 4‖H‖op²‖C‖F².",
    "progress_signal": "Show that the survival estimate still holds after leaving out the tested pair. Only then attempt the conditional crossing estimate for F(S₁,…,S_k)+xᵀHx/2, keeping its constants independent of k."
  }
]
