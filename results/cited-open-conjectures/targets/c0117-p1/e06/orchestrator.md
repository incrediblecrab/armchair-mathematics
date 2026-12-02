{
  "action": "deepen",
  "reason": "Inserting the new maximum splits the target difference into two terms with direct counting interpretations. This already proves the entire m=2 case: inserting at the beginning preserves LIS length, while inserting at the end increases it. The same split gives a testable sufficient condition for all m, without a deficit cutoff.",
  "hypothesis": {
    "idea": "Set a=m-1 and b=n. Let U_s(x) count insertions of a new maximum that increase LIS length, weighted by x to the original LIS length. Test whether J=P_a U_b-U_a P_b satisfies 0 <= J <= (b-a)P_a P_b coefficientwise for every 1<=a<b.",
    "why": "The exact identity P_{s+1}=(s+1)P_s+(x-1)U_s gives P_a P_{b+1}-P_{a+1}P_b=((b-a)P_a P_b-J)+xJ. The proposed upper and lower bounds therefore prove the conjecture separately for insertions that preserve and increase LIS length.",
    "compute": "Recover U_s by exact division from the existing rows and test both bounds at every available pair and degree. If they hold, seek a proof by conditioning permutation pairs on their total LIS length: a permutation of size s has exactly s+1-t increasing slots, where t is the shortest prefix attaining its full LIS length. The two bounds say that the conditional mean of t_long-t_short lies in [0,b-a]. If a bound fails, compute the full target coefficient at that degree and the next; only a negative full coefficient is a counterexample."
  }
}
