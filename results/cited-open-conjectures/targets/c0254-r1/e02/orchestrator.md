{
  "action": "deepen",
  "reason": "The 22-vertex hub is tight: each cap on a black hub forces a white port and contributes −1, giving D=−2. A cap that still forces a white port but contributes only +1 would give D=4 in three copies. Search for this reversal without requiring it: three different, less rigid arms could also exclude all targets.",
  "hypothesis": {
    "idea": "Recursive branching can produce three rooted arms whose attainable imbalances are incompatible at a common hub.",
    "why": "For an arm with one degree-two port and all other vertices cubic, two exact sets suffice. With an external black parent, let O and S contain the arm imbalances attainable with a white or black port, respectively, counting the parent edge when checking the port. A black hub permits all three ports in O, or exactly one in S. Global color reversal covers a white hub.",
    "compute": "Enumerate connected simple arms through 13 vertices as seeds. Grow them by joining two arms to a new port vertex, or to two terminals of a three-terminal block made by deleting a vertex of a small cubic graph, leaving the third terminal as the port. Compute O and S exactly by local enumeration and signed-sum convolution. Keep a realizing graph for each profile; discard a profile only if a no-larger arm has subsets in both bins, since substitution can then only remove attainable sums. Test triples including repetitions: the all-O sumset and each one-S sumset must all miss {−3,−1,1}. For a survivor, emit its edge list, check simplicity and cubicity, and independently certify unsatisfiability of the neighbor–vertex–neighbor constraints with |D|≤2."
  }
}
