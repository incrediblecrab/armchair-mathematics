{
  "action": "deepen",
  "reason": "The sweeps exclude every reduced step through 262144. Instead of raising that cutoff, vary the step while preserving four hits exactly. This reaches large steps without enumerating their residue classes.",
  "hypothesis": {
    "idea": "A four-hit pattern from the benchmark or the eight-hit near miss may recur at a much larger step and acquire enough additional hits to win.",
    "why": "Translate the four hit indices to 0,i,j,l and write t=q/w², where w is the first root. The other three hits require 1+it, 1+jt, and 1+lt to be rational squares. This gives a seeded elliptic curve E: Y²=(1+it)(1+jt)(1+lt), on which rational point addition supplies new slopes to test.",
    "compute": "Take all quadruples from the first 12 benchmark hits and from the eight listed hits of 49+120n. On each curve use P0=(0,1) and the known seed Ps at t=q/w². Enumerate P+2mP0+2nPs for P in {P0,Ps} and |m|+|n|≤4. For each distinct positive slope t=A/B in lowest terms, retain B square and A>262144, and verify all four hits directly. Scan B+jA for exact squares at signed offsets |j|<H(64), so hits before the anchor are not lost. For 5≤k≤64, test consecutive k-hit spans against H(k) strictly. Certify any win with N=H(k), q=A, the first square as a, and the k shifted indices and integer roots; otherwise report how many distinct progressions were tested."
  }
}
