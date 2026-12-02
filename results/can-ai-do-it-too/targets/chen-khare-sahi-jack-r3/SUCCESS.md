Verifier confirmed a counterexample.

CONSTRUCTION:
Use five variables, σ=1, τ=3/2, λ=(3,2,0,0,0), μ=(3,1,1,0,0). Form F=Pλ(x;τ)/Pλ(1₅;τ)−Pμ(x;τ)/Pμ(1₅;τ), with the paper's τ=1/α convention. On the freely generating power sums p₁,…,p₅ set φ(p_k)=(−1)^(k−1) and extend multiplicatively and linearly.

VERIFIER:
VERDICT:
{"refutes":true,"reason":"Conjecture 4 is false for n=5, σ=1, τ=3/2, λ=(3,2), μ=(3,1,1). Here λ majorizes μ. Since every generator is homogeneous, a semiring representation of F would give a nonnegative combination of degree-5 generator products. The linear functional below is nonpositive on every such product but positive on F.","certificate":"Set φ(p_k)=(-1)^(k-1) for 1≤k≤5. Exact Gram–Schmidt from (2.8)–(2.10), with power-sum weights zρ(2/3)^ℓ(ρ), gives (P(1₅),φ(P))=(2261/10,−1/50) for λ and (1938/13,−3/65) for μ. Thus φ(F)=−1/11305+1/3230=1/4522. Define L(f)=φ(f)−f(1₅)−6[x₁⁴x₂]f−(9/4)[x₁⁵]f. Repeating the reconstruction at σ=1 and enumerating all unordered degree-5 products of normalized Schurs and their strict majorization differences gives 77 products (omitting units and zero factors), with exact maximum L=0. Both extracted coefficients vanish on F by triangularity, since λ₁=μ₁=3. As F(1₅)=0, this gives L(F)=1/4522>0."}

