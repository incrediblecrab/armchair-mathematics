{
  "action": "deepen",
  "reason": "Target n=8200 with an unrestricted search. Folding each reflected pair into its sum lets two moment equations constrain three choices per pair instead of four. The factorization 8198=2·4099 also forces exact equalities between the tails and center before enumeration.",
  "hypothesis": {
    "idea": "Sieve the pair sums first; recover pair orientations only for survivors. This tests every profile, not just reflection-symmetric ones.",
    "why": "Normalize F(4100)=0 by complement. For k<4100 put H(k)=F(k)+F(8200−k) and D(k)=F(k)−F(8200−k). The even centered moments depend only on H∈{0,1,2}; the odd ones depend only on D, which is zero unless H=1. Moreover, deficit ≥4 forces the order-8198 difference to vanish. Modulo p=4099 this gives F(i)−2F(i+p)+F(i+2p)=0 for i=0,1,2. Booleanity makes each triple equal, so H(1)=0 and H(0)=H(2)=H(4099).",
    "compute": "For descending primes p>4100, set t=8200−p. Sieve ternary prefixes using Σ_{k=0}^t (−1)^k binom(t,k)(t−2k)^r H(k)≡0 mod p for r=0,2, starting at p=8191, t=9. Match extension blocks by their two modular sums. For surviving H, enforce the triple equalities and sieve D(k)=±1 at singleton pairs using r=1,3. Finish every survivor, including any center extension, with the four exact order-8197 windows. Report a counterexample only with its reconstructed support and integer certificate; report exclusion only if enumeration completes."
  }
}
