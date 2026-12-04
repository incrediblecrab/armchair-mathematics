{
  "action": "deepen",
  "reason": "At n=8203, two parity constraints eliminate all 24 nonzero surviving prefixes through index 12. This gives a single zero prefix for an unrestricted rigidity search; it does not yet exclude a later first nonzero entry.",
  "hypothesis": {
    "idea": "The only ternary asymmetry vector satisfying both exact centered moment equations at n=8203 is zero. Proving this would exclude 8203 and 8204.",
    "why": "Write B_k=(−1)^k C(n,k) on the half-row. Subtract n² times the zeroth equation from the second and divide by 8 to get the exact equation Σ B_k[k(k−n)/2]a_k=0. Since 8203=8192+11, Lucas gives odd B_k only at k=0,1,2,3,8,9,10,11. Using the established a₀=0 and a_{12−i}=−a_i, the zeroth equation mod 2 gives −a₄≡0, hence a₄=0 and its equal-parity partner a₁=0. The divided equation selects k=1,2,9,10 mod 2, giving a₁−a₃≡0. Thus a₃=0 and its partner a₂=0. The entire prefix vanishes, and the 4099-strip identities then force a₄₀₉₉=a₄₁₀₀=a₄₁₀₁=0.",
    "compute": "For each possible first nonzero index t=13,…,4098, normalize a_t=1 and run descending-prime prefix joins with 4101<p≤8203−t, retaining both moment congruences. Record the first empty join for each t. For any full survivor, test both integer equations exactly; a nonzero asymmetry alone is not a counterexample. Report a counterexample only after reconstructing a Boolean support and verifying M₀=M₁=M₂=M₃=0 exactly."
  }
}
