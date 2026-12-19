{
  "action": "deepen",
  "reason": "At (g,p)=(21,5), exponent 10 is attained, but exponents 11 and 12 remain possible. A genus-by-genus search at 5 can certify the lower-genus bounds needed for the mark-count reduction and detect an earlier counterexample if one exists.",
  "hypothesis": {
    "idea": "Test whether any genus through 21 has a 5-adic excess. At the first such genus h, a witness with the fewest marks must have n ≡ 1−2h mod 5. At h=21 this means n ≡ 4 mod 5; tuples containing τ₂ must be retained.",
    "why": "Normalized DVV permits an exact divisibility test without computing every rational integral. For an integral I, set C=24^h h!·∏ᵢ(2aᵢ+1)!! and N=CI. The normalized recurrence divides only by 2, so N is 5-integral. Writing E=ν₅(C) and q=⌊h/2⌋, excess is impossible if E≤q and otherwise occurs exactly when N is nonzero modulo 5^(E−q).",
    "compute": "Verify any missing base bounds through genus 11, then process h=12,…,21 in order. Partition 3h−3 into n positive parts aᵢ−1 at the required lengths; use the length filter only for candidate witnesses, not for recurrence subcalls. Evaluate normalized DVV at a shared precision at least as large as every required E−q. Recompute the first nonzero residue as a complete reduced rational certificate. If every test vanishes, the existing valuation −10 witness proves ν₅(D₂₁)=10."
  }
}
