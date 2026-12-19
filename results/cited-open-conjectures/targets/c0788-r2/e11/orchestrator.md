{
  "action": "deepen",
  "reason": "The reported exact cases support the conjecture, but none settles n=18. At threshold 37, a nine-direction average adds a pruning test before full coordinates are known, and the final coordinate choices reduce to exact constraints over F₃.",
  "hypothesis": {
    "idea": "Search unrestricted 37-point sets in C₁₈² using nested direction averages. Partition the 36 primitive directions by reduction modulo 3 into blocks of nine, then by reduction modulo 6 into triples.",
    "why": "The scores S=108P₁₈−36P₉−24P₆+8P₃−3P₂+T sum to 1944N. If N=0, choosing a minimum-mean block, then a minimum-mean triple within it, then its lowest-scoring member gives S≤M₃≤M₉≤0. Normalize that member to y. Its triple is y,y+6x,y+12x, so M₃ needs only x mod 3. The nine-member block varies the mod-2 direction independently, so M₉ needs only x mod 6.",
    "compute": "Enumerate height profiles up to affine symmetry. Enforce S≤0, then S≤M₃≤0 at the mod-3 split and M₃≤M₉≤0 at the mod-6 split, retaining equality. In each resulting cell write x=s+6u with u∈F₃. For an 18-point occupancy cancelling y and x mod 6, partially using a full cell or partially using two double cells attains every residual sum and rules out the profile. Otherwise encode each double by its missing u: one partial double gives a linear equality for avoidance; none gives a disequality. Solve these constraints jointly. For any survivor, output all 37 coordinates and independently compute the exact integer N by descending-cardinality subset DP; only N=0 certifies a counterexample."
  }
}
