{
  "action": "deepen",
  "reason": "At d=5, anchoring a two-point omission forces D to have a shift h with |D∖(D+h)|≤2. This restricts the shape of every possible counterexample, not just those in a chosen template.",
  "hypothesis": {
    "idea": "The maximum is 32 whenever |D|=5. Test this for all cyclic orders by classifying D along the cycles of h.",
    "why": "Pass to the downward closure of the omissions. If it contains only the empty set and singletons, anchoring one singleton confines the support to a translate of D−D, giving at most 1+|D−D|≤22 members. A strict winner therefore contains a pair, which we can translate to {0,h}. By the two-witness obstruction this pair lies in at least three distinct hosts, so |D∩(D+h)|≥3. Thus D consists of full h-cycles and at most two runs on the remaining cycles. If ord(h)>5, the only run-length partitions are 5, 4+1 and 3+2.",
    "compute": "Enumerate these shapes, including short cycles and nongenerating h. Group offset choices by the equality pattern of triple sums from D, not by a cutoff on n. For each pattern, pool the subsets of hosts containing {0,h} and discard omissions lying in fewer than three hosts globally. Test for a clique of size 33, joining X,Y exactly when X∪Y fits in a host. Triple-sum equalities suffice: pool coordinates lie in D−D, and fitting a union in a host is checked by matching differences from one of its points to differences in D. For any win, recover explicit modular parameters and verify every pair by a witnessing shift."
  }
}
