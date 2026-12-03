{
  "action": "team",
  "reason": "The Tits line action is an equality, not a violation. Three independent tests can reach unexamined actions; the first gives exact derangement counts from an ordinary character table alone, bypassing the missing subgroup fusions.",
  "hypothesis": {
    "idea": "Test prime-order element centralizers across simple groups, the full-rank action F₄(2)/Sp₈(2), and small-field unitary nonsingular-line actions with nontrivial determinant constraints.",
    "why": "If all order-p subgroups of G are conjugate, then g fixes a point in the conjugation action on xᴳ, for x of order p, exactly when p divides |C_G(g)|: by Cauchy's theorem the centralizer then contains an order-p subgroup, hence a conjugate of x. For F₄/B₄ the Weyl-group action has derangement proportion 1/3, close enough to warrant an exact small-field test. The unitary calculations so far cover only isolated dimensions with gcd(d,q+1)>1.",
    "compute": "1. Sweep available simple-group tables. Use power maps to identify primes with a single conjugacy class of order-p subgroups, not necessarily a single element class. For each, sum D=Σ|K| over ambient classes K with p∤(|G|/|K|). 2. For F₄(2)/Sp₈(2), compute the coset permutation character or a certified class fusion and sum the sizes of the missed classes. 3. For PSU_d(q), start with (q,d)=(2,6),(2,9),(3,6),(4,10). In the determinant-refined unitary cycle index, forbid size-one Jordan blocks at every norm-one eigenvalue and extract the determinant-one component. For any hit, report the explicit action, D, |G|, and the positive integer 89|G|−325D."
  }
}
