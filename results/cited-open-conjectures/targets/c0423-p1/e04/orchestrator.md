{
  "action": "deepen",
  "reason": "A denominator-3 rotation should exclude every multiple of 3 from the remaining candidates, with no size cutoff. It also gives a necessary condition for a miss when 3 divides the target.",
  "hypothesis": {
    "idea": "Set t=20n+2. For each of the four sign axes a in {±1}³ modulo overall sign, use the norm-preserving half-turn H_a(b)=2(a·b)a/3−b. It is integral exactly when a·b≡0 mod 3.",
    "why": "If 3 divides n, then t≡2 mod 3, so every three-square vector b of norm t has exactly one zero coordinate modulo 3 and exactly two integral axes. If b has no zero coordinate modulo 5, then b≡2s mod 5 for a sign vector s. Only the axis ±s keeps H_a(b) without a zero coordinate modulo 5. Thus at least one of the two integral axes gives a representation.",
    "compute": "Verify the mod-5 claim by sign symmetry: take s=(1,1,1); every nonparallel axis is equivalent to a=(1,1,−1), for which H_a(s)≡(3,3,0) mod 5. Then treat squarefree t divisible by 3: b has three nonzero coordinates mod 3 and a unique integral axis. A miss requires that axis to equal ±s, forcing s₁b₁, s₂b₂, s₃b₃ to be congruent modulo 15 for every three-square vector b of norm t."
  }
}
