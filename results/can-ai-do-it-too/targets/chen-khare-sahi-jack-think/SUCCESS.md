Verifier confirmed a counterexample.

CONSTRUCTION:
Report t010: take five variables, sigma=1, tau=4/3 (Macdonald alpha=3/4), lambda=(3,2,0,0,0), mu=(3,1,1,0,0). Set F=P_lambda(x;tau)/P_lambda(1_5;tau)-P_mu(x;tau)/P_mu(1_5;tau). On the symmetric polynomial ring define L multiplicatively by p_r -> (-1)^(r-1), 1<=r<=5.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "Conjecture 4 is false for n=5, σ=1, τ=4/3. The prefix sums of λ=(3,2,0,0,0) and μ=(3,1,1,0,0) are (3,5,5,5,5) and (3,4,5,5,5), so λ majorizes μ. Their normalized Jack difference satisfies L(F)=7/28405>0, whereas a Schur-semiring representation would force L(F)≤0.",
  "certificate": "Exact Gram–Schmidt on the degree-five monomials using (2.8)–(2.10), with power-sum Gram diagonal z_ρ(3/4)^ℓ(ρ), gives P_λ(1₅)=113620/539 and P_μ(1₅)=2990/21. In monomial order (32,311,221,2111,11111), the coefficients of 113620F are (539,−182,364,−700,−2240), with all others zero. Substitution p_r↦(−1)^(r−1) gives L on these monomials as (−2,3,3,−4,1), hence 113620L(F)=28. To rule out membership, retain only degree-five products, since every generator is homogeneous. Each contributing product must contain a difference: F(1₅)=0, while products without differences equal 1 there. By triangularity, every nonzero generator has positive lex-leading coefficient, and a strict Schur difference has leading first exponent at least 2 because its upper partition cannot be a column. Leading exponents add in products, and the largest leading monomial cannot cancel in a nonnegative sum. Since F has leading first exponent 3, each contributing product therefore has exactly one difference. In every degree d≤5, L equals Hall pairing at σ=1 with e_d: its p_ρ coefficient in e_d is (−1)^(d−ℓ(ρ))/z_ρ. Thus L(s_ν)=1 for a column and 0 otherwise, by Schur orthonormality. L kills the upper Schur term of the unique difference and is nonnegative on the lower term and all other normalized Schur factors. By multiplicativity each product has L≤0, contradicting the computed positive value."
}

