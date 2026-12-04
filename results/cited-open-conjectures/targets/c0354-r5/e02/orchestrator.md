{
  "action": "deepen",
  "reason": "The smallest reported trade adds m sets and deletes m+2. Several additions could share those deletions. An exact search over shifted families tests all such trades at once, without guessing the layers or block partition.",
  "hypothesis": {
    "idea": "Search first at p=q=m, n=2m+3, then at slack n-p-q=4 or 5, including p≠q. Test whether a shifted family has at least M+1 members, where M is the exact best product for that instance.",
    "why": "Simultaneous left-shifting preserves cardinality and both constraints. The search is small at low slack: a surviving rank-k set must lie within min(k-p,n-q-k) bit flips of some prefix [t]. Thus even the m versus m+2 regime can be searched without imposing additional symmetry.",
    "compute": "For sets A,B compute d=max over 0≤t≤n of (|A∩[t]|+|B∩[t]|−t). This is the exact minimum intersection among their left-shifts: prefix counts give the lower bound, and the first |B| points of ([n]\\A) together with the first d points of A, taken in increasing order from that union, give a shift of B meeting A at most d times. The minimum common omission is n−|A|−|B|+d. Discard sets failing either test against themselves; join two survivors if either pair test fails. Solve independent-set feasibility at target M+1, starting with slack 3. For any win, export the actual sets and independently verify every intersection, every union, and the strict cardinality gap."
  }
}
