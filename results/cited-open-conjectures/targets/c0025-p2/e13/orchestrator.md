{
  "action": "deepen",
  "reason": "The evidence favors the inequality. The point actions of PSL₃(2) and PSL₃(4) attain 2/7, close to 89/325. A single torus count can test the remaining irreducible stabilizers in this family and its unitary analogue without a catalogue.",
  "hypothesis": {
    "idea": "Every maximal-stabilizer action of simple PSL₃(q) or PSU₃(q) has derangement proportion at least 2/7.",
    "why": "Set ε=1 for PSL and ε=−1 for PSU. The irreducible cyclic torus has order t=(q²+εq+1)/gcd(3,q−ε), normalizer order 3t, and distinct conjugates intersect trivially. For a stabilizer H, put s=gcd(t,exp(H)). In each torus at least t−s elements have order not dividing exp(H), so δ≥(t−s)/(3t). Every prime divisor of t is 1 modulo 3 and hence at least 7. Thus s<t already gives δ≥2/7>89/325.",
    "compute": "Use the maximal-subgroup classifications to isolate H with t dividing exp(H); first discard any with t not dividing |H|. Treat subfield parameters symbolically, including primitive-prime-divisor exceptions. For surviving torus normalizers, count regular elements of the (2,1)-torus whose orders do not occur in H. For any unresolved exceptional pair, compute the exact omitted-class sum Σ1/|C_G(g)| on G/H and compare it with 89/325; a value below 2/7 alone is not a counterexample."
  }
}
