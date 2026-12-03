{
  "action": "deepen",
  "reason": "The 18-cell, b=33 slice admits an exact base-four test: the support determines the low digits, independently of the heavy-cell placement. This lets one computation serve many cap matrices. Start with the unresolved h=12 cases.",
  "hypothesis": {
    "idea": "Every remaining untwisted b=33 matrix has a 96-term witness once low digits can vary independently on all 18 cells.",
    "why": "On the support E, M=4B+3, so every selection is uniquely X=4Y+P with 0≤Y≤B and 0≤P≤3. For t=|Y|, precompute L_E(t): the residues −ΣP_g g/4 modulo 4 from profiles with |P|=96−4t and ΣP_g g coordinatewise divisible by 4, using integer coordinates before division. A witness exists exactly when ΣY_g g modulo 4 belongs to L_E(t) for some 11≤t≤24.",
    "compute": "Cache the tables per support orbit. Try P∈{0,2} first: a hit survives every 8H twist. For unresolved cases, compute the full low-digit tables by enumerating row and column margins with cell caps 3 and checking integral flow. Test high-digit residues by bounded subset-sum DP in C₄⁶. Save each successful Y to prune every B≥Y on that support. If a full B misses every table, output M and independently certify N₉₆=0 by exhibiting a violated rectangle for every admissible modulo-16 margin pair."
  }
}
