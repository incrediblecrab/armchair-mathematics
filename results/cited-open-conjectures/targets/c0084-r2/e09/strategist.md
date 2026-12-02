[
  {
    "idea": "Absorb the lifted start’s surplus by raising the top without adding enough edges at x. In (4,4,∞), fix x=abacb and w=babcbabcbab; test tops W≥w of length 11+r for r=1,2,3 with right descent b.",
    "why": "The evidence favors the assertion, but the length-preserving lifts do not test this mechanism. If m reflection endpoints at x belong to I_W but not I_w, then q_W(x)=1+m−r exactly. In particular, a coatom extension adding no endpoint makes x flat without removing any old vertex.",
    "compute": "Enumerate W by inserting r letters into every reduced spelling of w, retaining reduced results and deduplicating by group element. Keep only m=r−1. For each survivor, compute full-ideal degrees by single-letter deletions at every vertex, retaining nonreduced deletion products.",
    "progress_signal": "Separate extensions that flatten x from those that also retain or create a positive witness z≥x. A certificate gives W, z, and the complete list of upward reflection endpoints at x having right descent b, each of degree 11+r."
  },
  {
    "idea": "Remove a detector by passing from B_n to D_n on the same signed three-subset quotient, for n=6,7,8. In each group omit s₃, the swap of positions 3 and 4, from J.",
    "why": "Both quotients are indexed by the same signed three-subsets. A B_n sign-flip detector changes one selected sign without changing the absolute subset. No D_n reflection can reach that subset from the start: a signed swap either changes the absolute subset or changes zero or two selected signs. The detector’s subset can therefore survive as a witness but not as a neighbor.",
    "compute": "Tabulate Bruhat order on the maximal representatives separately in B_n and D_n; there are at most 448 subsets per group. Prioritize B_n zero starts with a sole positive eligible detector given by a sign flip. Transfer the start, detector, and top by subset, then recompute comparability and degrees using all n(n−1) D_n reflections. Use coset maxima for ideal membership, but require the reflected element itself to be maximal for eligibility.",
    "progress_signal": "The decisive intermediate case is a flat D_n start with the transferred detector still comparable and positive. Its sign pattern already rules out adjacency; list the degrees of every other eligible upward endpoint to establish whether a replacement exists."
  },
  {
    "idea": "Look for incompatible singleton detectors across a right G₂ parabolic. Use the four-node chain p–a–b–q with consecutive braid orders 3,6,3, all other pairs commuting, and J={a,b}.",
    "why": "The two arms distinguish the two descents. A positive neighbor retaining only a and another retaining only b would satisfy both singleton tests without satisfying the joint test. By Lemma 6.1, each coset other than xW_J receives at most one reflection endpoint from x, so neither hidden endpoint can supply a joint detector by raising it to its maximum.",
    "compute": "Take w=v(ab)³ with v minimal modulo W_J and both p,q in its support. For each prefix length 6 through 11, test the first 64 such v in shortlex order p<a<b<q, or all if fewer. Build each ideal and its full reflection degrees. At every flat x in M_J, tally positive actual upward endpoints y by the exact mask D_R(y)∩J.",
    "progress_signal": "Record the counts for masks {a}, {b}, and {a,b} separately. Positive counts for both singleton masks and zero for the joint mask give a counterexample: either singleton endpoint is an explicit witness. Emit its word and degree together with the degrees of all joint-eligible endpoints."
  }
]
