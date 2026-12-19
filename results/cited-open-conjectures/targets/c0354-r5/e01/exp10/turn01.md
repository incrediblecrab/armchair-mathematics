REPORT:

The planted-interval hypothesis is ruled out for **every** allowed parameter choice. The interval never adds more members than it forces out of \(K\). For \(q\ge2\), it forces out strictly more, even when the starting split is not maximizing.

For an exact test at a maximizing split, take \(n=13,\ p=q=2,\ a=b=2\), with \(U=[6]\), \(V=\{7,\ldots,12\}\), \(z=13\), \(P=\{1,2\}\), \(D=\{7,8,9\}\), and \(T\) the first \(t\) elements of \(\{10,11,12\}\). The five admissible product sizes from Katona’s formula are \(772,930,968,930,772\), so \(|K|=968\) is the benchmark.

| \(t\) | Planted outside \(K\) | Deleted from \(K\) | Final size |
|---:|---:|---:|---:|
| 1 | 31 | 294 | 705 |
| 2 | 21 | 238 | 751 |
| 3 | 16 | 192 | 792 |

For the deletion count, exactly three \(V\)-traces fail the \(D\)-test: the two-element subsets of \(D\). Each deletes all 44 choices on \(U\cup\{z\}\). Among the remaining traces, meeting \(T\) in \(0,1,\) or at least \(2\) elements deletes a further \(12,1,\) or \(0\) choices per trace, respectively.

**Why the deficit cannot reverse.** Fix \(p-1\) coordinates of \(P\) present and \(q-1\) coordinates of \(D\) absent, defining a subcube \(H\). The entire planted interval lies in \(H\). After removing the fixed coordinates, the modified family in \(H\) is \((1,1)\): every pair still shares at least one present and one absent coordinate. Its size is therefore at most \(|H|/4\) by the paper’s \(w(m,1,1)=1/4\). But \(K\) already occupies **exactly** \(|H|/4\): its two remaining block conditions are strict majorities of present and absent coordinates on disjoint odd blocks of sizes \(2a+1\) and \(2b+1\), and \(z\) is free. Outside \(H\) there are only deletions.

For \(q\ge2\), at least one such outside deletion is unavoidable: take \(F=U\cup E\), where \(E\subseteq D\) has size \(|D|-q+1\le b\) and contains a coordinate fixed absent in \(H\). Then \(F\in K\setminus H\), but \(|D\setminus F|=q-1\), so it is deleted. This rules out the proposed construction, not counterexamples of other forms.
