[
  {
    "idea": "Recover all signed layers for μ=(3,3,2,2,1,1) and (4,3,3,2,1) without a new Gram specialization.",
    "why": "This has the highest payoff from existing data: it opens every untested k for both shapes. Two candidate numerators agreeing at slopes S differ by a multiple of ∏_{s∈S}(t−q^s), of q-degree ΣS. Slopes 4,5 already exceed the first bound A=8. For the second, slopes 1,3,4,5 sum to A=13, leaving only a multiplier in t, uniquely fixed by setting q=1.",
    "compute": "Use the actual Gram-certified polynomials, recomputing them if only counts survive. Multiply by (1−q)^n and interpolate N=[sλ]Jμ in the boxes (A,L)=(8,34),(13,32). At slope 1 use Pμ=sμ; at q=1 use N(1,t)=([sλ]e_{μ′})∏_c(1−t^{leg(c)+1}). Check the interpolation identities and Taylor vanishing below order n. For bᵢₕ=[q^i t^h]N, test C(k,d)=Σ_{i+kh≤d} bᵢₕ binom(d−i−kh+n−1,n−1). Use direct division for untested k≤A and the log’s band/gap differences for k>A, skipping the settled column target.",
    "progress_signal": "Nonnegative differences certify whole chambers. A negative difference only identifies a chamber to investigate; a counterexample requires an admissible (μ,λ,k,d) with the exact integer C(k,d)<0."
  },
  {
    "idea": "Merge the near-column hook proposals into one three- or four-product test. Start at k=4 with μ=(6,4,3), λ=(4,1^9).",
    "why": "This is the cheapest direct search for a negative coefficient: the target is a difference, but no large Gram matrix is needed. If μ₂=k, interlacing and the column product force every surviving branch ν to have ν₁=k.",
    "compute": "Let B_r be the sum over horizontal strips μ/ν of size r of (cμ/cν)ψ_{μ/ν}∏_{(i,j)∈ν}(q^{j−1}−q^{ki})/(1−q)^n, where c is (1.1) at t=q^k and ψ is the monic P branching weight. Schur Pieri gives B_r=F_r+F_{r+1} for normalized hooks of first part r. With r₀=μ₁−k, the target F_{r₀+2}=B_{r₀+1}−B_{r₀}: the latter sum has just ν=(k,μ₂,…), and the former deletes one further allowed corner. Scan μ=(k+2,k,k−1), then tails (2,1), (k−1,1), (k−1,2) after (k+2,k), and μ=(2k+1,k,k,2,1). The opposite endpoint uses the same computation: for μ=(N,3,3,2,1), k=3, test F_{N−1}=B_{N−1}−B_N.",
    "progress_signal": "Combine the terms before exact polynomial division. A negative coefficient of the resulting hook polynomial counts; a negative summand does not."
  },
  {
    "idea": "Test the two-term k=2 boundary μ=(N,3,2), λ=(N+1−a,a,1^4), starting with (N,a)=(13,5).",
    "why": "These six-row targets were outside the logged strips. The Littlewood–Richardson bound S_j(ρ)≤S_{2j}(λ), where S_j sums the first j parts, leaves only μ and its cover ν=(N+1,2,2) among contributing ρ≥μ.",
    "compute": "For N≥6 and 2≤a≤floor((N+1)/2), compute B_{λρ}=Σ_{α,β}q^{|β|}c^λ_{αβ}c^ρ_{αβ} for just ρ=μ,ν. Put Eμ=∏_c[arm(c)+1+2leg(c)]_q. The target is Q=Eμ(B_{λμ}−q[N−2]_q B_{λν}/[N]_q). The ratio is [sμ]Pν: removing the common (2,2,2) rectangle reduces it to the one-row coefficient. Verify [N]_q Q by multiplication back.",
    "progress_signal": "Only two Littlewood–Richardson sums and one exact division are needed per pair. Report a degree d with [q^d]Q<0, not the sign of the cover correction."
  },
  {
    "idea": "Give the all-k search a finite fallback when forward differences fail; start the new shapes with μ=(4,3,2,1).",
    "why": "Setting q=1 before specialization gives a positive product whose interior coefficients grow one power of k faster than a uniform bound on the signed error. This bounds the search for actual negative coefficients without assuming that every forward difference is nonnegative.",
    "compute": "For N=[sλ]Jμ, put A=Σarm, w_c=leg(c)+1, L=Σw_c, D=A+kL−n, c=[sλ]e_{μ′}>0 for λ≤μ, and M=Σ|coefficients of (N(q,t)−N(1,t))/(1−q)|. Reuse recovered layers, or decode a Gram-certified slope A+1: 11 for (4,3,2,1), then 17 for (4,4,3,2) and for the proposed target (3,3,2,2,1^4) of (4,4,3,2,1). Verify divisibility and use reciprocity to keep d≤D/2. Once (L−2)k≥A+n−2, unimodality of c∏[kw_c]_q gives, for k≤d≤D/2, the lower bound c binom(k+n−2,n−1)−M binom(D+n−2,n−2). Isolate its largest nonnegative root to bound the remaining k; use chamber tests to prune them. For d<k only N(q,0) contributes, giving a univariate polynomial in d for d≥A.",
    "progress_signal": "An exact cutoff plus edge root isolation leaves only finite integer tests. A negative lower bound is inconclusive; evaluate the signed-layer sum at the candidate integer pair."
  },
  {
    "idea": "Unify the one-cell-inside boundary searches by branching only in the short tail, starting with k=3, μ=(3m−1,3,2), λ=(m,m,m,2,1,1), m=4.",
    "why": "Only the two highest powers of one variable are needed. The growing first row never enters a Gram solve: the starting family needs P-basis conversions only through degree five. The same calculation covers the degree-nine Pieri lifts.",
    "compute": "Write μ=(R−1,τ), R=S_k(λ), A_k=1+q+⋯+q^{k−1}, and f_r=[y^r]sλ[A_k(X+y)]. Compute f_R and f_{R−1} by Schur branching. The normalized target is Eμ times ([Pτ]f_{R−1}−Σ_{ξ=τ−□}([Pξ]f_R)ψ_{(R,ξ)/τ}), with Eμ=∏_c[arm+1+k leg]_q. Indeed the highest y-branch of P_{(R,ξ)} is y^R Pξ with weight one. After τ=(3,2), use τ=(4,3,2) with (k,R,λ)=(3,3m,(m,m,m,3,3,2)) or R=4k, λ=(4^k,3,3,2), omitting the overlap.",
    "progress_signal": "Each parameter gives the full target polynomial from small-tail data and at most one correction per removable corner. Inspect the exactly combined polynomial for a negative degree."
  },
  {
    "idea": "Collapse the saturated k=2 and k=3 boundary proposals to degree-five seed checks instead of scanning growing shapes.",
    "why": "At exact saturation S_k(λ)=N=μ₁ there is no subtractive branching correction. All dependence on the long row factors into polynomials with nonnegative coefficients, so increasing N cannot expose a failure if the seed is positive.",
    "compute": "Write μ=(N,τ), λ=(γ,β) with γ the first k rows and |γ|=N. The highest y-branch of sλ[A_k(X+y)] is y^N sγ[A_k]sβ[A_k X]. Thus F(μ,λ)=(Eμ/Eτ)sγ[A_k]F(τ,β), where F denotes the normalized Schur coefficient and Eμ/Eτ is just the product of [arm+1+k leg]_q over the new row. Use τ=(3,2): test β=(2,2,1) for the proposed k=2 family, and β⊢5 with β≤τ for k=3, reusing the known column value. This includes β=(2,1,1,1), the proposed two-term k=3 case.",
    "progress_signal": "Positive seed polynomials settle the corresponding infinite saturated families. A negative seed coefficient would itself be a smaller explicit counterexample; there is no need to infer its sign after lifting."
  },
  {
    "idea": "Probe nearly rectangular shapes through the fixed complement β=(5,3,2,1), starting at k=5.",
    "why": "This reaches much larger objects at fixed seed degree 11. Unlike the saturated-row lift, the prefactor is a quotient, so positive seeds alone do not certify the lifted coefficients.",
    "compute": "For 5≤k≤30 take μ=(2k−1,2k−2,2k−3,2k−5). For 0≤j≤5 set η=(2^j,1^{11−2j}) and λ=(2^{4k−11+j},1^{11−2j}). Finite-alphabet complementation after Macdonald duality gives F(μ,λ)=q^{(k−1)(4k−11)}Eμ F(β,η)/Eβ, with Eρ=∏_{c∈ρ}[arm+1+k leg]_q. Compute the seeds from (2.1), using the column formula for j=0, and verify the lifted quotient by multiplying back by Eβ.",
    "progress_signal": "A negative coefficient in a seed or in the exactly divided lift gives an explicit object and degree. The rational prefactor in isolation is not a sign test."
  }
]
