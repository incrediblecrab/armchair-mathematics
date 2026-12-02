[
  {
    "idea": "A width-three cover gives an exact counterexample: n=5, σ=1, τ=3/2, λ=(3,2), μ=(3,1,1).",
    "why": "Let F be the target difference. Since F is homogeneous of degree 5 and F(1)=0, any semiring representation can retain only degree-5 products containing a difference. Every nonzero Schur generator has positive lex-leading coefficient, so the largest first-part width among the products cannot cancel. F has width 3, whereas every nonzero difference has width at least 2: a column is minimal in its degree. Thus every contributing product contains exactly one difference.",
    "compute": "Define the multiplicative specialization φ(p_k)=(-1)^(k-1) for k=1,…,5. Write Jρ(t)=Pρ(x;t)/Pρ(1₅;t). In degree at most 5, homogeneity makes φ(Pρ) equal to (-1)^|ρ| times the principal specialization Pρ(1ᴺ;t) continued polynomially to N=-1. The paper’s box formula therefore gives φ(Jρ(t))=∏_{(i,j)∈ρ}(it-j+1)/((6-i)t+j-1). At t=1 this is positive on columns and zero on every noncolumn, by the box (1,2). Hence φ is nonpositive on every Schur difference and nonnegative on every bare Schur generator. Every product allowed above has φ≤0.",
    "progress_signal": "At t=3/2 the four common boxes of (3,1) contribute -1/3230. The remaining box contributes 2/7 for λ and 1 for μ. Thus φ(F)=(-1/3230)(2/7-1)=1/4522>0. This excludes the full semiring, not just the cone, and disproves (4.5)."
  },
  {
    "idea": "Test whether appending a zero to the proved two-variable rectangular covers produces a failure immediately above σ=2: take n=3, λ=(k+1,k-1,0), μ=(k,k,0), k=3,4,5.",
    "why": "Appending a zero preserves the pointwise inequality by Lemma 3.13, but that lemma does not transport a semiring decomposition. At τ=σ the target is itself a generator, so its parameter derivative can detect departure through a supporting face.",
    "compute": "Write D(t)=Jλ(t)-Jμ(t), normalized in three variables. Enumerate degree-2k products G of normalized 2-Jacks and dominance-cover differences, retaining products with at least one difference. In monomial coordinates solve the rational feasibility problem L(G)≥0 for every G, L(D(2))=0, L(D′(2))=-1. Compute the derivative with the paper’s parameter convention α=1/t.",
    "progress_signal": "If feasible, test τ=2+2^(-m) with increasing m until L(D(τ))<0 exactly; the derivative guarantees termination. The rational L and that finite τ certify a three-variable failure without relying on column extraction."
  },
  {
    "idea": "Test the monomial base σ=0 for a negative coefficient in ordered gaps, starting with n=5, λ=(a,3,2,1,0), μ=(a,2,2,2,0), a=3,4,5.",
    "why": "Substitute x_i=y_i+⋯+y_n. Every Muirhead semiring element then has nonnegative coefficients. Indeed, for a unit transfer from exponents A≥B≥1, pairing swapped terms in the orbit average gives the factor (uv)^(B-1)(u-v)(u^(A-B+1)-v^(A-B+1)). This is (u-v)² times a polynomial with nonnegative coefficients, and the square of a difference of ordered coordinates is the square of a sum of gaps.",
    "compute": "At τ=1/3, 3/2, 5/2, compute each normalized Jack difference exactly, substitute the five gap sums, and scan its rational coefficients. These targets have degrees 9 through 11 and require no product enumeration.",
    "progress_signal": "One negative coefficient, reported with its gap exponent vector and exact value, separates the target from JS⁰ even if all positive-orthant evaluations are nonnegative. A clean scan rules out only this particular obstruction."
  }
]
