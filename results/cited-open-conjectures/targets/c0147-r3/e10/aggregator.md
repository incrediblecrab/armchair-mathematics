[
  {
    "idea": "Settle the entire remaining k=2 two-row chamber symbolically instead of scanning individual families.",
    "why": "This gives the most coverage for the least work. It absorbs the proposed two- and three-term cancellation scans and explains why even a negative partial sum can give an exact zero. The evidence favors positivity, not a counterexample.",
    "compute": "Write C for the full normalized Schur coefficient, [j]=(1−q^j)/(1−q), and L_μ=∏[arm+k(leg+1)]. For μ=(a,b), a>b≥1, and λ=(r,s,h,w) padded with zeros, suppose b>s+w. Set E=min(r+w+2,s+h+2) and M=L_μ/([a−b+1][b+1][a+3]). Pair complementary z-exponents in (1−z)²(1−qz)(1−z/q)s_λ(1,q,z,qz). Evaluation at z=1,q makes the formal sum of all three paired projection terms zero. Subtracting the omitted term gives C=q^(h+w)M[r−w+3][s−h+1][E−b−1][a−E+3] for b≤E−2, and C=0 for b≥E−1.",
    "progress_signal": "The boundary is checkable on the same λ=(15,9,6,3): μ=(18,15) gives [q⁹]C=1, whereas μ=(17,16) gives C=0. The product settles all parameters in the chamber, not just these checkpoints."
  },
  {
    "idea": "Test one size-11 coefficient at k=3 to decide positivity for an infinite rectangle-complement family.",
    "why": "Only one untested seed is needed, with no interpolation in k. Every lift multiplier is coefficientwise positive.",
    "compute": "Compute S=C((5,4,2),(3,2,2,2,1,1);3) from (2.1) and (1.1). For B≥3 take μ_B=(3B−2,3B−4,3B−5) and λ_B=(B³,(B−1)²,(B−2)³,B−3), omitting zero parts. Complementation in the nine-letter Schur alphabet and three-variable Macdonald alphabet gives C(μ_B,λ_B;3)=q^(9B−22)(D_μB/D_(5,4,2))S, where D_ν=∏[arm+1+3leg].",
    "progress_signal": "At B=3 the multiplier must be q⁵[3][4][8][12][13]; increasing B adds q⁹ and nine positive q-integers. A negative seed coefficient is itself a witness. A nonnegative seed certifies every lift."
  },
  {
    "idea": "Use one-box Pieri to turn inexpensive two-row inputs into new three-row tests.",
    "why": "This tests a signed difference not settled by positivity of the inputs. The k=2 inputs now have product formulas, the k=3 inputs admit a determinant shift, and the first k=5 case reuses the logged degree-51 onset rather than resampling it.",
    "compute": "Use parent ν and target μ=(ν,1). Test (k,ν,λ)=(2,(6N,4N),(4N,3N,3N,1)) for N=2,…,6; (3,(3N+2,3N),(N+2,N+1,N,N,N,N)) for N=2,…,12; and (5,(m,m−1),((h+1)³,h⁶)) for h=3,5,7 and m=(9h+3)/2. If p_ξ is the monic one-box Pieri weight, put w_ξ=p_ξL_ν/L_ξ. Compute C(μ,λ;k)=(Σ_{τ:λ/τ is one box}C(ν,τ;k)−Σ_{ξ≠μ}w_ξC(ξ,λ;k))/w_μ, where ξ runs over the other children. Obtain missing two-row inputs by full two-variable projection.",
    "progress_signal": "The quotient must divide exactly in ℤ[q]. Start with N=2 at k=2 and h=3 at k=5. Only a negative coefficient after both sibling subtractions and division counts; confirm it independently from (1.1)–(2.1)."
  },
  {
    "idea": "Keep the computation at size ten while increasing the first row of μ=(N,4,3,1).",
    "why": "A first-row deficit of two leaves exactly three signed branching layers. The expensive tail tables can be reused across N, but positivity of those tables does not settle their difference.",
    "compute": "Start with λ=(N−2,3,2,2,2,1), N=8,…,24 and k=2,…,8. More generally use λ=(N−2,σ), σ⊢10 with σ₁≤N−2. Extract [z^(N−2)s_σ] from L_μP_μ(z,X)∏_{x∈X}(1−x/z). This equals L_μΣ_{j=0}²(−1)^jΣ_η ψ_{μ/η}[s_σ](e_jP_η), over horizontal strips μ/η with |η|=10−j. Use exact Macdonald branching weights and vertical-strip Schur Pieri.",
    "progress_signal": "Only η=(4,3,1) enters the size-eight layer. After combining all three layers over ℚ(q), the result must be an integer polynomial; a negative entry identifies N, σ, k and d without a size-(N+8) search."
  },
  {
    "idea": "Factor forced specializations before certifying the rectangular seed μ=(5,5,5), λ=(2⁷,1) for all remaining k.",
    "why": "The eight-letter length obstruction at k=1,2 and the rectangular zero at k=3 reduce the all-k difference order from 14 to 11. The same seed controls an unbounded family, so this is more informative than testing isolated larger rectangles.",
    "compute": "Recover F=[s_λ]J_μ(q,t) exactly and divide by (q−t)(q²−t)(q³−t), checking zero remainder. The quotient R has bidegree at most (24,27). For k≥4 restore C=q⁶[k−1][k−2][k−3]G_k, where G_k=R(q,q^k)/(1−q)¹². Divide directly for k=4,…,24. For k≥25 use the exact binomial coefficient sum for G_k: at d=jk+r test Newton differences through order 11 in k−25 for fixed r≤24, or in (k−r−1,r−25) for r≥25. The same method applies next to μ=(3s+1,3s,3s−1), λ=(3^(3s)), s=2,3,4, removing ∏_{j=1}^s(q^j−t): at k=s the Schur projection is a single rectangular Macdonald index different from μ.",
    "progress_signal": "A nonnegative seed for k≥6 certifies μ=((2m+1)³), λ=(2^(3m+1),1), k=m+3, m≥3: its multiplier is q^(3(k−1)(k−5))∏_{l=0}²∏_{v=6}^{2m+1}[v+kl]. A negative difference or negative coefficient of G_k is inconclusive; test the restored C."
  },
  {
    "idea": "Extend the exact four-layer calculation to the first untested degree band, then reuse it for the delayed-onset pair and its perturbations.",
    "why": "This directly addresses the log's false negatives from omitted layers. For 3k≤d<4k, retaining t⁰ through t³ is exact, regardless of how large k is.",
    "compute": "First test only 3k≤d<4k for the logged μ=(5,5,2,2),(6,5,2,2),(6,5,3,2), all dominated λ and 2≤k≤16, modulo (q⁶⁴,t⁴). For μ=(7,5,3,2,2) test λ=(4,4,4,4,2,1),(5,4,4,3,2,1),(4,4,4,3,2,2) at k≥3 and d<4k. Test the fourth band also for ((7,5,3,3,1),(4,4,4,4,2,1)) and ((6,6,3,3),(5,4,4,4,1)). For these all-k calculations retain q through the arm sum A=36,37,36 respectively. With b_ai=[q^a t^i s_λ]J_μ, evaluate Σ_{a+ki≤d}b_ai binom(d−a−ki+n−1,n−1). Check k≤A directly; for k>A and d=jk+r use differences through order n−1 in k−A−1 at fixed r≤A, or in (k−r−1,r−A−1) otherwise.",
    "progress_signal": "Each entry is a full coefficient in the specified window. Nonnegative Newton differences certify a whole range; a negative difference only directs a search for an explicit integer point where the full sum is negative."
  },
  {
    "idea": "Move the strongest two-row k=2 cancellation controls to k=3, outside the completed five-part scan.",
    "why": "The three- and four-part targets remain inexpensive to project. They distinguish what happens after a long but finite k=2 delay from what happens after an identically zero k=2 coefficient.",
    "compute": "In increasing initial size test (μ,λ)=((4N+1,4N−1),(3N,2N,2N,N)), N=2,…,8; ((10N,8N),(8N,6N,4N)), N=1,…,8; and ((12N,10N),(11N,6N,3N,2N)), N=2,…,12. At k=3 set A=(1,q,q²), b=μ₂, and expand s_θ(A+zA)=Σ_i f_{θ,i}P_(n−i,i)(1,z;q,q³) by triangular subtraction for θ=λ,μ. Inspect the exact quotient L_μf_{λ,b}/f_{μ,b}.",
    "progress_signal": "The k=2 controls have onset 3N, onset 4N, and exact zero respectively. At k=3 compare full quotient coefficients, not shifts in onset or signs of individual projection terms."
  },
  {
    "idea": "Test one-box neighbors of a lifted rectangular zero using only three-variable constant terms.",
    "why": "Unlike general four-row Gram elimination, this Pieri subtraction needs just a determinant power and that power times e₁. The seed zero is an input, not a result to count again.",
    "compute": "At k=3 take m=0,1,2, h=5+3m, ρ=(h,h,h), α=(h+1,h,h), β=(h,h,h,1), and ζ=((m+2)⁷,m+1,m). Take λ obtained by adding a box to ζ with length at most nine. Compute d_{ξθ}=[s_θ]P_ξ for ξ=ρ,α by constant-term projection of s_θ(Y+qY+q²Y) against P_ξ(Y⁻¹) with weight ∏_{i≠j}∏_{v=0}²(1−q^v y_i/y_j), normalized by the same projection for θ=ξ. Put R_θ=Σ_{τ:θ/τ is one box}d_{ρτ}−d_{αθ}; the target is L_βR_λ/R_β.",
    "progress_signal": "Skip λ=(2⁸) at m=0 as a negative candidate: its only predecessor is the seed zero, and its α term complements to Macdonald index (1,1) and Schur target (2), also zero by triangularity. Test the remaining neighbors after exact division."
  },
  {
    "idea": "Merge the three-column proposals into one exact three-variable Weyl extraction.",
    "why": "These targets go beyond adjacent-weight subtraction: up to six signed terms contribute. Rectangle complementation makes the smallest pilot substantially cheaper than computing its original Macdonald polynomial.",
    "compute": "Set A_k=(1,q,…,q^(k−1)), X=(x,y,z), Δ=(x−y)(x−z)(y−z), ν=λ′. Extract [x^(ν₁+2)y^(ν₂+1)z^ν₃]ΔJ_{μ′}(A_kX;q^k,q)/(1−q)^n. Start at k=3 with m=3N, μ′=(m³,(m−1)⁴,m−2), λ=(3^(8N−2)), N=2,…,6: complement μ′ in (m⁹) to compute just P_(m,2,1⁴), extracting the rectangular Schur weight (N+2)³ and restoring q^(21N−12)∏_{c∈μ′}[3arm(c)+leg(c)+1]. Then test k=2, μ′=(2m−1,2m−2,m+1,m,2), λ=(3^(2m)), m=4,5,6; and k=3, μ′=(4+m,4+m,3,3,2,2,1,1), m=0,…,4, ν=(ceil((n−c)/2),floor((n−c)/2),c), c=2,3,4.",
    "progress_signal": "In the last family the third block must carry at least two boxes, so at most two, four and six Weyl terms survive for c=2,3,4. Use this as a support check, then verify any negative signed total on the original μ from (1.1)–(2.1)."
  },
  {
    "idea": "Use exact centered moments as a lower-priority all-k witness filter near the adjacent-weight equality.",
    "why": "A violated moment inequality guarantees an actual negative coefficient, but passing every inequality proves no coefficientwise result. This ranks below direct coefficient tests.",
    "compute": "For μ′=(10,4,3,2,1) and λ=(3^j,2^(10−2j),1^j), j=1,2, set H=75k. Compute M_r=r![u^r]exp(−Hu/2)C(exp(u)) for r=0,2,4 from the regular specialized Gram form and normalized cell factors. Since deg_k M_r≤20+r, exact values at k=1,…,25 determine the moments. Isolate real roots to test integer k≥1 for M_r≥0, M₂²≤M₀M₄, 4M₂≤H²M₀ and 4M₄≤H²M₂.",
    "progress_signal": "At a violating integer k, recompute the full C and extract an explicit d and negative integer [q^d]C. Without that coefficient, report no counterexample."
  }
]
