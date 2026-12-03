{
  "action": "swarm",
  "reason": "A single balanced Boolean function with singletonSum greater than the square root of its degree would refute P by iteration. This gives an exact finite search target while a separate line investigates the upper bound.",
  "direction": null,
  "hypothesis": {
    "idea": "Search for a balanced seed g with singletonSum g > √d and fourierDegree g ≤ d. In parallel, try to prove the reverse inequality using Booleanity.",
    "why": "Under disjoint-block self-composition, balance makes singleton sums multiply, while degrees are submultiplicative. A strict seed advantage therefore grows exponentially relative to √degree.",
    "compute": "For small n and d, maximize the integer objective ∑ₓ g(x)∑ᵢ sign(xᵢ) over signs g(x), imposing balance and vanishing Walsh sums above level d. Check a positive optimum A by the exact comparison A² > 4ⁿd. Do not impose permutation symmetry, which could exclude the seed."
  }
}
