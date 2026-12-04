{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search for 13 disjoint blocks in an asymmetric seed rather than 26 in a balanced table. Three copies of the seed would turn a local witness into a violation of the square bound.",
  "hypothesis": {
    "idea": "Find a Boolean function g with g(0) = false, 13 disjoint sensitive blocks at zero, sensitivity at most 2 on false inputs, and sensitivity at most 6 on true inputs.",
    "why": "Let F be the OR of three disjoint copies of g. At a false input, at most 3·2 coordinates are sensitive. At a true input, a sensitive coordinate must belong to the unique true copy, so there are at most 6. Yet F has at least 3·13 = 39 disjoint sensitive blocks at zero, and 39 > 6². The logged amplification argument would then give ¬P.",
    "compute": "Shrink the 13 blocks to inclusion-minimal rows. Each has width at most 6, since every bit is sensitive at its true endpoint; at most two rows are singletons. Search row-width profiles by SAT, initially imposing permutation symmetry within rows and among equal-width rows. Use one Boolean variable per orbit and count single-bit neighbors with multiplicity when enforcing the two sensitivity caps. Pin zero false and each completed row true. If needed, split symmetry classes; UNSAT rules out only the tested class. For a SAT hit, export the orbit table and certify its weighted neighbor counts and the OR construction in Lean."
  }
}
