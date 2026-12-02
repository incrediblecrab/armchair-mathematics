[
  {
    "idea": "A four-legged spider with only one leaf adjacent to its hub gives a counterexample to both problems: S(15,12,2,1) has n=31 and [e_(3,2^14)]X=7.",
    "why": "The hub is the unique degree-4 vertex. In a partition without singleton blocks, the 2-vertex leg can either stay attached or become a block of size 2. Those two choices suffice for CPET. Testing types without singletons is enough: absorb all singleton parts into one other part, realize that type, then peel leaves from the enlarged block.",
    "compute": "Here is a reproducible exact certificate. Let U={0,...,31} minus {13,14,15} and V={0,...,29} minus {13}. These are the allowed prefix cuts along the spine starting at the 12-leg end, with the short leg attached or detached, respectively. Set R_D(empty)=true and R_D(A)=(sum(A) in D) AND any(R_D(A minus one a) for a in A). Accept lambda if R_U(lambda), or if it contains a 2 and R_V(lambda minus one 2). For the coefficient, work modulo z^2: set f_0=1 and f_j=sum(f_i*w(j-i) for i in D with i<j), in increasing order for positive j in D. Use w(1)=0, w(even)=-2, w(odd d>=3)=d*z, and W(D)=[z]f_max(D). This is Theorem 4.1's cut sum: the unique odd block contributes its size, each even block contributes -2, and the overall sign (-1)^14 is positive.",
    "progress_signal": "All 1,238 partitions of 31 without singletons pass R. The two exact cut sums are W(U)=-11 and W(V)=-9; detaching the 2-leg contributes one extra even block, giving -11-2*(-9)=7. Thus neither the leaf condition nor strict negativity holds."
  },
  {
    "idea": "Strict negativity also fails when the proposed leaf condition does hold. Take adjacent vertices h and q, attach two leaves and an 8-edge path to h, and one leaf and a 10-edge path to q. This non-spider has n=23 and [e_(3,2^10)]X=5.",
    "why": "The two leaves at h force the unique triple in a partition of type (3,2^10): it must be h with those leaves, and the remaining matching is unique. Thus even b_(3,2^10)=1 does not force the coefficient to be negative.",
    "compute": "With no singleton blocks, the three leaves must stay attached to their parents. The spine therefore has weights eight 1s, then 3, then 2, then ten 1s. Its allowed prefix cuts are D={0,...,23} minus {9,10,12}. Apply R_D to every partition of 23 without singletons and use the same W(D) recurrence; the overall sign is (-1)^10=1.",
    "progress_signal": "All 253 partitions without singletons pass, and W(D)=5. This independently refutes Problem 4.9 without relying on a spider or on failure of Problem 4.6."
  },
  {
    "idea": "Search for an even-order counterexample to Problem 4.6 by modifying a perfectly matched spider while preserving its matching.",
    "why": "Even-order CPET requires a perfect matching, which itself rules out two leaves at any vertex. Building the matching in from the start isolates the hard question: can the tree realize all the other types too?",
    "compute": "Start with S(2a,2b,2c,1), a>=b>=c>=1, at orders n=2(1+a+b+c) in {26,34,38}. Number the long arm v_1,...,v_(2a) outward. For each 1<=j<a, replace edge v_(2j)v_(2j+1) by v_(2j-1)v_(2j+1). The hub keeps exactly one leaf, a new degree-3 vertex appears, and every matched edge survives. Filter first on all two-part types and types with at most two distinct sizes. For survivors, test every remaining nonsingleton type by recursively peeling an edge-side whose size is a requested part. This is exact because contracting the blocks of any connected partition gives a tree with a leaf block.",
    "progress_signal": "A survivor with a recorded cut list for every nonsingleton type certifies an even-order counterexample. If the family is exhausted, retain one missing type per parameter; that rules out the tested family, not even-order CPET in general."
  }
]
