REPORT:

**No counterexample exists among the proposed five-block profile unions.** At \((n,p,q)=(30,2,2)\), the exact maximum is **170,532,508** for every one of the 169 cut pairs \((a,b)\). They reduce by block permutation to 28 distinct block-size multisets. All 28 have certified upper bounds; no search was unfinished.

Every partition attains the bound: retain exactly the profiles with \(u_1+u_2\ge8\) and \(u_3+u_4+u_5\le7\). Their total weight is
\[
\left(\sum_{i=8}^{14}\binom{14}{i}\right)
\left(\sum_{j=0}^{7}\binom{16}{j}\right)
=6476\cdot26333=170532508.
\]
The attained minima are **two common ones and two common zeros**: the members \([1,8]\cup[15,21]\) and \([7,14]\cup[22,28]\) intersect in \(\{7,8\}\) and both omit exactly \(\{29,30\}\) in common. Evaluating Katona’s one-factor formula over all split sizes gives the same global product benchmark, attained at splits 14 and 16.

For the upper bounds, the searches discarded profiles failing either self-test and marked a pair as conflicting exactly when \(I<2\) or \(Z<2\). They allowed multiple incomparable profiles on the same rank. Branches closed when the remaining total weight, or an integer-weighted cover by cliques of conflicting profiles, could not raise the selected weight above the benchmark. Each such clique pays for at most one retained profile. For the starting cuts \((12,18)\), the initial cover bound was \(188,280,766\), but all 46 leaves closed at or below \(170,532,508\). Across all 28 classes, **1,999 leaves closed in 3,970 search nodes**.

Thus varying the outer cuts never gained even one set. This rules out the stated hypothesis, not a counterexample from a family that selects only part of a profile.
