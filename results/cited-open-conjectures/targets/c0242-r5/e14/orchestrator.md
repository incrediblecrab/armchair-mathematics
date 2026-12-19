{
  "action": "deepen",
  "reason": "No counterexample is known from these searches; the evidence favors the conjecture. At 8224, folding the two restrictions to 8223 resolves the 8191 join and leaves only 11 ternary entries in the 4093 join. This gives a smaller exhaustive search than branching on the deepest occupied pair.",
  "hypothesis": {
    "idea": "Prove that both restrictions G_s(i)=F(i+s), s=0,1, are palindromic. Their overlapping reflection identities then give F(i)=F(i+2); the normalized zeros F(0)=F(1)=0 force F to be constant.",
    "why": "For either restriction put a_i=G_s(i)-G_s(8223-i), 0≤i≤4111. Degree ≤8220 forces B·a=H·a=0, with B_i=(-1)^i C(8223,i) and H_i=(-1)^i C(8221,i-1), H_0=0. The known zero strips give a_0,…,a_25=0 and a_4099,…,a_4111=0. Modulo 8191 the H row reduces to (3259,-2832,4060,-435,30,-1)·(a_26,…,a_31)=0. Its only ternary solution is zero: the only nonzero residues of the first three terms within 466 of zero are ±427, neither attainable by the last three. The B row then forces a_32=0. This holds for both restrictions.",
    "compute": "At 4093 enumerate the 3^11 assignments on [33,37] and [4093,4098], the only unfixed entries in the two Lucas rows. Join survivors at 8179, then branch on the first nonzero a_i and prioritize primes whose rows end just beyond it. Also impose the exact constraint Σa_i=0: modulo 4111 every H_i for i≥1 is −1, and fewer than 4111 entries remain free. Exhaustion of nonzero vectors excludes 8224. If any survive, lift to full Boolean profiles with all untouched bits live; report a counterexample only for an explicit nonconstant profile with four exact integer moment zeros."
  }
}
