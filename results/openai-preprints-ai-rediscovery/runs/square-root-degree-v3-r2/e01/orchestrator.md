{
  "action": "team",
  "reason": "P is equivalent to the sharp bound on balanced functions alone. Pursue three lines: search for a finite balanced counterexample, seek a proof of the sharp balanced bound using Booleanity, and formalize the reduction and amplification lemmas in Lean so either outcome transfers to P.",
  "direction": null,
  "hypothesis": {
    "idea": "A single balanced Boolean seed with singletonSum A > √d, where d is its degree, disproves P by iterated block composition.",
    "why": "Balance makes singleton sums multiply under block composition, while degrees are at most multiplicative. Conversely, in sign notation g(x,z) = z f(zx) is balanced, preserves every original singleton coefficient, and has degree at most d+1. Flipping the new coordinate if necessary makes its singleton coefficient nonnegative. Thus the sharp balanced bound would give P with C = √2 for d ≥ 1; degree zero is immediate.",
    "compute": "For each tractable (n,d), maximize ∑ₓ f(x)∑ᵢ sign(xᵢ) over ±1 truth tables with zero mean and zero Walsh sums on sets larger than d. Skip pairs where ∑ₓ |∑ᵢ sign(xᵢ)| ≤ 2ⁿ√d. Certify a positive candidate objective M by the integer comparison M² > 4ⁿd and an exact Walsh transform."
  }
}
