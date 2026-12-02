{
  "action": "deepen",
  "reason": "The monomial graphs S = {(t,t^a,t^b) : t ∈ F_p} contain the sharp three-axis example: for p=3h+1 and (a,b)=(1+h,1+2h), the three values of t^h give three independent rays. Other exponents allow directions from different pairs of rays to coincide, which the three-axis bound does not address.",
  "hypothesis": {
    "idea": "Search for a monomial graph with at most p directions, using multiplicative symmetry to count them exactly.",
    "why": "For 2 ≤ a < b ≤ p−1, the functions 1,t,t^a,t^b are linearly independent: a nonzero polynomial of degree at most p−1 cannot vanish on all p inputs. Thus every parameter pair gives p distinct, nonplanar points; only the direction count needs testing.",
    "compute": "Sweep all exponent pairs for primes 7 ≤ p ≤ 101 first. For r ∈ F_p other than 1, put Q_k(r)=(r^k−1)/(r−1). The exact normalized direction set is the union over r of {(1,u^(a−1)Q_a(r),u^(b−1)Q_b(r)) : u ≠ 0}, since every secant has endpoints indexed by u and ru, including r=0. Deduplicate whole orbits and retain the minimum d−p and its parameters for each prime. For any d ≤ p, independently enumerate all unordered point pairs and output their distinct normalized directions as the certificate."
  }
}
