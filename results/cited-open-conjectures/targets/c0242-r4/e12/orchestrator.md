{
  "action": "deepen",
  "reason": "The n=1353 join has a large family that need not be enumerated: all 27 endpoint pairs can agree, independently, and contribute zero modulo 1327. Searching their signed differences keeps that entire family as one case without losing any profiles.",
  "hypothesis": {
    "idea": "Use a ternary meet-in-the-middle search for the first prime, then impose the second prime on the Boolean variables that remain free.",
    "why": "For n/2<p≤n, put r=n−p and D_k=F(k)−F(p+k). Lucas's theorem reduces the four necessary moment equations modulo p to Σ_{k=0}^r (−1)^k C(r,k)k^j D_k=0 for j=0,1,2,3. Each D_k=0 ties two bits without fixing their value; each D_k=±1 fixes both. At n=1353, p=1327 gives r=26, so the two half-tables require only 3^13+3^14=6,377,292 entries in total.",
    "compute": "Match opposite four-residue keys modulo 1327, retaining every collision. For each resulting difference vector, impose its ties and fixed bits before joining modulo 1321. Even the all-zero vector leaves only 39 free bits among the 66 endpoints of that second join, before fixing F(0)=0. Pass survivors to the exact interval-lattice search. Cross-check the compressed join against direct enumeration on small rows, then prioritize dimensions above 8192 with tractable first two joins. Count a hit only for an explicit nonconstant profile with all four full integer moments zero."
  }
}
