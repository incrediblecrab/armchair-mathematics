{
  "action": "deepen",
  "reason": "At 8281, it suffices to exclude a much smaller target: any counterexample must occupy a layer with folded index at least 3310. A cubic that vanishes at the reflection of the leading occupied layer gives this cutoff without assuming the profile is reflection-symmetric.",
  "hypothesis": {
    "idea": "The unrestricted modular joins at 8281 can exclude occupation at every folded index from 3310 through 4140. The remaining layers then cannot cancel in the four moment equations.",
    "why": "Let t be the largest occupied folded index min(k,8281−k), reflect so F(t)=1, and put a=8281−2t, x=8281−2k. Test the cubic P(k)=(x+a)(x²−(a+4)²). It vanishes at the reflected leading layer. At folded index t−j the two layers contribute with the same weak sign because 8281 is odd; only j=1 and even j≥4 oppose the leading term. Relative to that term, their combined magnitude is at most |j−2|b^j/2, where b=[t/(8282−t)](1+3/a), by bounding the binomial ratio geometrically and using (1+j/(a+2))(1+2j/a)≤(1+3/a)^j. For t≤3309, b≤3309·1666/(4973·1663)<2/3. Thus the total opposing ratio is at most b/2+b⁴/(1−b²)²≤73/75<1, contradicting vanishing of the cubic moment.",
    "compute": "Reproduce the 8281 zero-band seed, then join all four order-8278 rows modulo 8243 on the eleven unset bits per side, retaining every labeled match. Continue at 8237 and with the paired sieves 3989/7963 and 3889/7759. Track whether any compatible assignment occupies folded indices 3310–4140; once none can, the cubic closes the dimension exactly. If full profiles survive, compute M_0 through M_3 as integers before reporting a counterexample."
  }
}
