{
  "action": "deepen",
  "reason": "Search for a counterexample whose value depends only on a low-rank binary syndrome. Unlike a cyclic-orbit relaxation, this represents an actual truth table: a positive result gives a finite witness to check in Lean.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Set f(x)=g(Ax) over F₂, with g(0)=0. Search jointly over g and the multiplicity m_a of each nonzero column type a of A. Low rank keeps the table for g small without imposing the same limit on the number of input bits.",
    "why": "At syndrome y the sensitivity is exactly the sum of m_a over types with g(y+a)≠g(y). A minimal sensitive block at zero uses linearly independent column types: deleting a zero-sum subset preserves its syndrome. Fractional packing on types with capacities m_a is exact, since each type-level block can distribute its weight uniformly over concrete copies.",
    "compute": "Enumerate normalized tables through rank four up to linear change of basis, then extend to rank five. For fixed g and integer one-sided caps u₀,u₁, maximize packing weight q using integer multiplicities, linear sensitivity budgets at every syndrome, and fractional weights on independent type sets S with g(ΣS)=1. Test positive integers t for t q > max(t u₀,u₁)², including t=1. For a hit, extract rational weights and verify the OR-composed witness against the amplification lemma."
  }
}
