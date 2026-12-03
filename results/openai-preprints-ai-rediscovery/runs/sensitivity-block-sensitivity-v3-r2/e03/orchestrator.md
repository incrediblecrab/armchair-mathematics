{
  "action": "deepen",
  "reason": "Search compositions in which different coordinates receive different inner gadgets. Iterating one gadget misses this case, and a short composition tree can represent a function on more than 16 bits without enumerating its truth table.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Track each normalized gadget by three integers: its maximum sensitivities s₀ and s₁ on the two output fibers, and its block sensitivity t at zero. These summaries suffice to compose nonconstant gadgets exactly on disjoint variables.",
    "why": "For an outer gate g with g(0)=0, the parent sensitivity on fiber b is the maximum, over g(x)=b, of the sum of child sensitivities s_{xᵢ} over sensitive coordinates i. The parent packing number at zero is the maximum size of a multiset of minimal accepting blocks of g in which coordinate i occurs at most tᵢ times. Each occurrence can use a distinct block from child i's packing; conversely, disjoint parent blocks cannot consume more than tᵢ sensitive blocks in child i.",
    "compute": "Enumerate normalized outer gates of arity at most four, starting with the identity summary (1,1,1). Compose unequal child summaries, pruning a summary when another has both sensitivities no larger and packing no smaller. Keep a witness tree for each survivor and test t > max(s₀,s₁)² after every composition. A hit gives a finite witness for the reported unit-bound equivalence; report the gate, depth, and sensitivity limits of any negative search."
  }
}
