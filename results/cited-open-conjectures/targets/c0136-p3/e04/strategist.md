[
  {
    "idea": "At (g,p)=(21,5), test I=⟨τ₂¹¹ τ₂₄ τ₂₇⟩₂₁. One identifiable group of terms in its DVV recursion already has valuation −11, one below the conjectured −10.",
    "why": "Pivot on τ₂ and split the remaining marks as (τ₂⁵,τ₂₄) in genus 10 and (τ₂⁵,τ₂₇) in genus 11. Each child gains a τ₀. By string, lowering its large exponent gives the logged valuation−5 witness; lowering a τ₂ has multiplicity 5 and cannot cancel that witness by the known genus-wide bounds. The two split orders cancel the factor 1/2, and binom(10,5)=252 is a 5-adic unit. The remaining DVV divisor 15 gives valuation −11.",
    "compute": "Evaluate the whole parent by exact DVV, keeping this split subtotal separate. Also test the three variants obtained by raising a τ₂ instead of the large exponent in either or both logged witnesses before adjoining the pivot. Use the closed two- and three-point functions as recursion base cases.",
    "progress_signal": "Holmes gives ν₅(T₄₂)=12, so a nonzero residue of 5¹²I modulo 25 certifies an excess. A zero residue for the displayed parent proves that other DVV terms cancel the identified contribution; the split subtotal alone is not a counterexample."
  },
  {
    "idea": "Test the entire five-point stratum at p=5 in genera 13 and 14, starting with ⟨τ₂ τ₃ τ₇ τ₁₂ τ₁₇⟩₁₃.",
    "why": "The five-variable Eynard–Mitsios polynomial P₅ has Schur coefficients with a factor 5 in the denominator, unlike P₄. The proposed tuple has five distinct exponents, so extracting its individual coefficient avoids the cyclic-orbit cancellation in the logged equal-exponent test. Its double-factorial product has 5-adic valuation 13, against a conjectured denominator exponent of only 6.",
    "compute": "Use (3-21) and the 5-by-5 determinants (3-27). Accumulate the Schur polynomial with coefficients b_μ=24^(−g)·∏_{(i,j)∈μ}(2j−2i+3)·Σ_{r,ν}12^r D_{r,5}(ν)Q_{ν,μ}. Its coefficient of u^a is J_a=⟨∏τ_ai⟩·∏(2a_i+1)!!. Recover all coefficients together by alternant division in descending dominance order. Only five-row shapes of weights 41 and 44 are needed; retain tuples with every a_i≥2.",
    "progress_signal": "For the starting tuple, J_a nonzero modulo 5⁷ is exactly the excess test. For the complete scan, report a reduced integral with denominator exponent at least 7 in genus 13 or 8 in genus 14. If neither occurs, the whole five-point stratum is excluded in both genera, not just the starting tuple."
  },
  {
    "idea": "Test a squared dilaton factor at (g,p)=(42,7): I=⟨τ₇ᵃ τ₁₀ᵇ⟩₄₂ for (a,b)=(7,9) and (4,11).",
    "why": "Both tuples satisfy 6a+9b=123. For n=a+b, adding two τ₁ marks multiplies I by (82+n)(83+n), respectively 98·99 and 97·98. Each multiplier has valuation 2 at 7. Thus recovering I from the two-dilaton integral J tests a precise divisibility requirement: the conjecture requires ν₇(J)≥−12, not merely ≥−14. Holmes allows an excess here since ν₇(T₈₄)=16.",
    "compute": "Use the two-time KdV string solution u=x+t₇R₇[u]+t₁₀R₁₀[u], with standard Gel'fand–Dikii normalization R₁=u. Put c=ℏ²/12. At x=0 extract J=a!b![ℏ⁸⁴t₇ᵃt₁₀ᵇ](u³/3+c(2u·uₓₓ+uₓ²/2)+c²uₓₓₓₓ), the two-dilaton KdV density. A single truncation at a≤7, b≤11 covers both targets; by dimension each coefficient of ℏ²ʰt₇ᵃt₁₀ᵇ in u has just one possible x-power, 6a+9b−3h+1.",
    "progress_signal": "Divide J by the stated integer multiplier and reduce. A valuation ν₇(J)<−12 gives an explicit admissible I with denominator divisible by 7¹⁵. Otherwise these two resonant tuples are excluded; the small valuation of the multiplier is not itself evidence against the conjecture."
  }
]
