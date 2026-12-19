{
  "action": "deepen",
  "reason": "The search through one million favors the conjecture. A more informative next step than raising the cutoff is to test whether an exact rotation argument rules out counterexamples in three entire residue classes.",
  "hypothesis": {
    "idea": "Every t=20n+2 congruent to 3, 5, or 6 modulo 7 has a three-square representation with a coordinate divisible by 5, and hence represents n by P.",
    "why": "Legendre's theorem gives a three-square triple v. If it is bad (no coordinate divisible by 5), then v≡2s modulo 5 for a sign vector s. The proposed rotations that preserve badness are an inverse pair about the axis s. If both can be iterated integrally, the finite sphere forces periodicity. Their rotation angle has cosine 1/7, so only axis vectors are periodic. An integer axis vector has norm squared 3k², impossible for t≡2 modulo 4.",
    "compute": "For each a∈{−1,1}³ set R_a(v)=(v+2(a·v)a+4a×v)/7. Exhaust modulo 7 to check that exactly two moves are integral whenever v·v≡3,5,6. Separately exhaust modulo 5 to check that, from v≡2s, only a=±s avoid a zero coordinate, and both fix v modulo 5. If both checks pass, absence of a good triple would force every iterate of R_s to be integral, giving the contradiction above."
  }
}
