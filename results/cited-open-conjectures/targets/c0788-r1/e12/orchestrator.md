{
  "action": "deepen",
  "reason": "At n=16, test a family not confined to two projected rows. Splitting the columns by parity reduces the initial search from 8^14 normalized cores to one list of 8^7 half-profiles and an exact compatibility test.",
  "hypothesis": {
    "idea": "Look for a 33-point avoiding set consisting of the 16 pairs {(x,f(x)),(x,f(x)+8)}, one per column x, plus one arbitrary outside point. Here f:C16→C8 is unrestricted; the earlier paired-core search prescribed the pair sums.",
    "why": "Write x=2i+s. For each parity half s, record the support M_s of (Σi,Σf(2i+s)) modulo 8 over eight-point selections that take exactly one point from at least one pair. If M_0 intersects (4,0)−M_1, the core already has a 16-term zero sum: the horizontal sum is 2·4+8=0 mod 16, and switching a singly used pair chooses the required vertical lift.",
    "compute": "Normalize f(0)=f(1)=0 by one global shear and translation. Enumerate the 8^7 half-profiles, group identical 64-bit support masks, and join only disjoint reflected masks, retaining their underlying profiles. For each surviving core compute exact D_16(0). If it vanishes, test every outside point w for D_15(−w)=0. Report any passing core and w explicitly and recompute D_16(0) on all 33 points; if none pass, record the survivor counts and exclude only this family."
  }
}
