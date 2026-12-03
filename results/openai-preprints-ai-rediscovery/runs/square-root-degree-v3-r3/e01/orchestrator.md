{
  "action": "swarm",
  "reason": "A single balanced finite example can settle notP by iteration, whereas ruling out small examples cannot settle P. Pursue the finite search alongside an upper-bound argument that uses Booleanity.",
  "direction": null,
  "hypothesis": {
    "idea": "Search for a balanced Boolean gate g of degree at most d with singletonSum g > √d. In parallel, look for an obstruction from the Fourier identities imposed by g² = 1.",
    "why": "Under composition on disjoint blocks, a balanced inner gate has zero constant coefficient. Consequently singleton sums multiply, degrees are submultiplicative, and balance is preserved. After k iterations the ratio is at least (singletonSum g / √d)^k.",
    "compute": "For small n,d, maximize the integer objective A = ∑ₓ g(x)∑ᵢ sign(xᵢ) over signs g(x), imposing ∑ₓ g(x) = 0 and zero Walsh sums above level d. Try odd gates first to eliminate all even-level constraints. A witness needs only the exact checks A > 0 and A² > 4ⁿ d, not a certificate of optimality."
  }
}
