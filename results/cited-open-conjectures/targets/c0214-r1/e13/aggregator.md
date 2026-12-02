[
  {
    "idea": "Batch the two-boundary perturbations of the 57-cell seed. Set λ₀=(23,20,19,15,14,13,9,8,7,3,2,1), μ₀=(14,13,12,11,10,9,8). Increase outer parts 2,4,7,10 by 0–2, 0–3, 0–3, 0–3 respectively, and shorten a suffix of μ₀ by one.",
    "why": "Eight inner partitions cover 1,536 endpoints, including the separately proposed 15 single-cell perturbations. The seed has positive linear coefficient 1/14486550; its small relative descent gap is a control, not evidence of failure.",
    "compute": "For each inner partition, sweep to the largest outer endpoint, retaining disconnected intermediates. Read off c_k=((Z−I)^k)_{μ,λ} for every endpoint through k=75. With D=lcm(1,…,75), compute S=Σ_k (−1)^(k−1)(D/k)c_k. The same vector gives the full polynomial Ω(t)=Σ_k c_k binom(t,k).",
    "progress_signal": "Recover the seed value first. S<0 certifies the explicit pair's negative linear coefficient; retain λ, μ and the integer vector c. Skip duplicate endpoints in later searches."
  },
  {
    "idea": "Merge the corner-obstruction dilations into one complete-kernel search. Start at width 13 with λ=(N,…,N−a−b+1,c,…,1), μ=(a+b,…,b+1), N=a+b+c+d, and 1≤a,b,c,d≤6. Include the reflected complementary cuts, starting with (13,12,11,9,8,7,5,4,3,1)/(10,6,2), before the larger dilations.",
    "why": "One small core can decide the linear sign for infinitely many hooks. The two failed corner orders motivate the choice of profiles, but neither an individual increment nor a negative Bernstein coefficient is a counterexample. Widths through 12 already have hook certificates.",
    "compute": "Compute the complete marked kernel K by deletion, identifying reflected cores via K_dual(x)=K(1−x). For a self-dual core, test K(1/2) first. If Bernstein nonnegativity does not settle the sign, isolate roots exactly. Given K(a/(a+b))<0 with positive integers a,b, extend the first row by p=na and prepend r=nb singleton rows above its new tip, translating the core by (r,r). For K=Σ B_j x^j(1−x)^(d−j), evaluate M=Σ B_j(p+j)!(r+d−j)!/(p+r+d+1)!.",
    "progress_signal": "K≥0 on [0,1] rules out every hook on that core as a linear witness. A negative interior value guarantees some finite n with M<0; record that n, the hooked shape and the exact moment."
  },
  {
    "idea": "Test two surviving diagonal cells by an exact determinant-subtotal identity. For k=6,…,9 choose μ from one part of each pair {2i−1,2i}, 1≤i≤k, and let λ contain the complementary parts of {1,…,2k+2}. Omit previously checked complementary cuts.",
    "why": "These shapes have at most 5k+3 cells. Unlike the failed fractional-subtotal test, this subtotal has an exact target whose overshoot is equivalent to a negative coefficient.",
    "compute": "Adjoin (k+2,k+1) to P=λ/μ to form the ordinary skew shape Q. For each intermediate ν of length k+1, compute Fν=Ω_{ν/μ}, Gν=Ω_{λ/ν} and Ω_Q by ordinary skew determinants. A filling with last two diagonal labels a≤b has b−a extra completions, one per separating threshold. Faulhaber summation gives ℓ(P)=[t]Ω_Q−Σν B(Fν(z)Gν(−z)), where B(z^s)=B_s and B₁=−1/2.",
    "progress_signal": "An exact subtotal strictly greater than [t]Ω_Q gives a witness. Verify the difference by strict chains on P; no individual determinant product suffices."
  },
  {
    "idea": "Split maxima of the 57-cell seed and decide all first-row arm lengths. For each S⊆{4,7,10} containing 10, increase both λ₀ᵢ and λ₀ᵢ₊₁ by one for i∈S, keep μ₀, then extend row one by p≥0.",
    "why": "Only four kernels are needed. The split at row 10 introduces the (4,3,1) corner profile, while the arm tests whether its local cancellation survives in the complete coefficient.",
    "compute": "Write the complete kernel as K(x)=Σ_{j=0}^d h_j x^j. The arm has linear coefficient L(p)=Σ_j h_j/(p+j+1). Clear the positive denominator ∏_{j=0}^d(p+j+1), isolate the numerator's real roots, and test which negative intervals contain a nonnegative integer.",
    "progress_signal": "An integer p with L(p)<0 gives the explicit extended partition and rational certificate. If there is no such integer, the entire four-family arm search is settled, not just a finite prefix."
  },
  {
    "idea": "Test self-dual graded shapes with five minima and five maxima. For 9≤g≤12, s∈{4,5}, choose five indices I⊆{1,…,g} containing 1,g with gaps at most s. In 1≤i≤j≤2g+s−1 set A={(i,2g−i):i∈I}, B=A+(s,s), and P=↑A∩↓B.",
    "why": "This changes both shared-predecessor and shared-successor structure, rather than adding another maximum to the tested two-minimum family. Grading approximately halves the interpolation cost.",
    "compute": "Take SD_λ=↓B and SD_μ=(↓B)−P. With m=|P|, h=2s+1 and ε=(m−h) mod 2, graded reciprocity gives Ω(t)=t(t+1)⋯(t+h−1)(2t+h−1)^ε R(t(t+h−1)). Recover R from exact filling counts at t=1,…,1+floor((m−h)/2).",
    "progress_signal": "R(0)<0 certifies ℓ=(h−1)!(h−1)^ε R(0)<0. Even when R(0)≥0, expand the recovered polynomial and check every coefficient; no additional filling counts are needed."
  },
  {
    "idea": "Remove two successive least cells and one greatest cell from a truncated staircase. For 13≤N≤24 and 4≤h≤N−2, set α=(N,…,N−h+1), μ=(2), and shorten the last part of α by one to get λ.",
    "why": "This needs only straight-shape counts. Deleting a forced endpoint takes a backward difference, so the third difference computes the requested skew polynomial itself, not a sign proxy.",
    "compute": "Write Ω_α(t)=t(t+1)⋯(t+H−1)G(t), H=N+h−1. Recover G from exact counts at t=1,…,|α|−H+1. The target linear coefficient is Σ_{j=0}^3 binom(3,j)j!(H−1−j)!G(−j). Start with small h.",
    "progress_signal": "A negative weighted sum certifies (λ,μ). If all four G(−j) are nonnegative, their positive weights immediately rule out a linear failure for that pair."
  },
  {
    "idea": "Unify the three-diagonal completion and row-count-jump searches. Start with the seven fixed-area periodic cases: k=3,4,5, μ={6i+2,6i+3,6i+6:0≤i<k}, λ=μ∪{6k+1,6j+1,6(k−1−j)+4}, 0≤j≤floor((k−1)/2), with parts sorted.",
    "why": "These first cases have only 12k cells. The five-row moving-endpoint, six-row completion and dented-rectangle proposals all have the same three surviving diagonal cells; they do not require separate sign criteria.",
    "compute": "For P with three new diagonal cells, complete the three cells immediately below them to obtain ordinary Q. Pin the diagonal labels to a≤b≤c. Each pinned P-filling has V=(b−a+1)(c−b+1)(c−a+2)/2 completions. Sum the pinned Q-counts divided by V separately for each triple, then interpolate Ω_P exactly. Alternatively, count strict chains on P grouped by diagonal-entry jumps (3),(1,2),(2,1),(1,1,1).",
    "progress_signal": "A negative coefficient of the unweighted Ω_P is decisive. For a linear hit, the signed strict-chain sums over all four jump groups must add to that same negative rational."
  },
  {
    "idea": "Merge the unequal two-row tail searches, then increase the interface to three rows. Use μ₀ and replace the first two parts of λ₀ by (21+p,20+q), p≥q≥1. Scan fixed sums 6,12,18,24,36 and the additional cases q≤12, p−q∈{1,2,4,8}. For three rows replace the first three parts by (23+n,22+n,21+n), n=0,1,2,4,8.",
    "why": "Pinned counts are reusable across all tail lengths. Fixed-area comparisons distinguish a change of inequalities from a change of degree. The three-row interface costs more, so test it after the two-row cases.",
    "compute": "For labels 1,…,t pin the two base entries in column 21 to u≤v. Multiply their pinned count by binom(t−u+p,p)binom(t−v+q,q)−binom(t−u+q,q−1)binom(t−v+p,p+1), then sum. For the three-row base pin column 23 and append n columns by transfer over weakly ordered triples. In both cases interpolate the complete count through its cell degree.",
    "progress_signal": "Recover 1/14486550 at the two-row control (p,q)=(2,0), using zero for an out-of-range binomial. Only a negative coefficient after summing all pins counts."
  },
  {
    "idea": "Widen the internal seam of the 57-cell seed at fixed area. Use μ₀ and λ=(23+n,20+n,19,15,14,13,8+s,7+s,7,3,2,1), 2≤s≤4, 0≤n≤12. The s=1 slice is already in the tail search.",
    "why": "Moving cells from the top overhang to the internal overlap changes the inequalities across the cut, unlike the tested seam permutations. The cost grows with the number of pinned seam labels.",
    "compute": "Cut between rows 7 and 8. Count upper and lower fillings with tuples u,v pinned in columns 15,…,14+s. Compute Ω(t)=Σ_{u≤v} A_t(u)B_t(v), comparing componentwise. For m=57+2(n+s−1), evaluate ℓ=Σ_{j=1}^m (−1)^(j−1)binom(m,j)Ω(j)/j.",
    "progress_signal": "Compare exact values at fixed n+s. A negative ℓ, verified by strict chains on the uncut shape, certifies the corresponding (n,s); a decrease alone does not."
  },
  {
    "idea": "Bend a width-two strip around C=(16,15,…,5)/(4,3,2,1). Extend its first two rows by p columns, translate by (r,r), and prepend r rows occupying columns 15+p+r and 16+p+r, with p,r independently in {2,3,5,8}.",
    "why": "The vertical strip depends on two different horizontal-tip labels, an interaction absent from a single-corner hook. Rank it last because the base already has 116 cells and the transfer must retain both labels.",
    "compute": "Pin the first two entries of column 16 of C. Append p columns by transfer over weakly ordered pairs. If the upper entries of the final two columns are a,c, multiply by the number of weak r-step pair chains bounded componentwise by (a,c). Sum to obtain Ω(t); with m=116+2p+2r compute c_k=Δ^kΩ(0) through k=m.",
    "progress_signal": "Retain p,r and the integer vector c for any negative Σ_k (−1)^(k−1)c_k/k. This is the linear coefficient of the bent shape, not of a pinned subtotal."
  }
]
