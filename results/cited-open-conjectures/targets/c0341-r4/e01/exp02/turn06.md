REPORT:

**No counterexample. Every tested cap attained the full interval \(D\in[-1,1]\).** The twist therefore never obstructed gluing: averaging the two endpoint colorings gives \(D=0\), not merely an imbalance close to zero.

| Test | Exact result |
|---|---|
| 960 distinct labelled complementary-route doubles, 120 per core and \(k\in\{2,4,8,15\}\) | Every expanded double had odd girth \(2k+3\); every cap attained \([-1,1]\). |
| 477 unit-edge skeletons with a planted odd path between opposite rim vertices, \(k\in\{2,3,4\}\) | Every odd-girth-admissible complementary completion attained \([-1,1]\). |
| 232 icosahedral and 206 cuboctahedral labelled cuts with connected crossing-edge graph | Every admissible complementary completion attained \([-1,1]\) **for all \(k\ge1\)** when every crossing edge carried a unit route. |
| 24 undoubled single-route icosahedral cores with the missing diagonal restored by routes of lengths \(2\) and \(2k+1\) | All were feasible at the conjectured ratio and still attained \([-1,1]\). |

**Why the interval is exact.** Put \(x=k-z_{02}\) and \(y=k-z_{13}\). The two opposite-pair color unions are disjoint and use total mass \(2k+x+y\), so \(x+y\le1\) and \(|D|=|y-x|\le1\). For the reverse inclusion, the computation checked rational witnesses for **both** endpoints over the 1,792 rim-compatible patterns, clearing denominators and verifying vertex masses and path constraints with integers. At their midpoint the diagonal overlaps agree, so the seven rim color classes match after the twist. Relabeling and gluing yields an actual \(((2k+1)M:kM)\)-coloring for a common denominator \(M\).

The all-\(k\) result is a finite reduction, not an extrapolation. Let \(L\) be the largest crossing-edge distance between endpoints of a same-shore edge. Its routes \(2s\) and \(g-2s\), where \(g=2k+3\), require \(2s\le L\) by odd girth. The computation checked base cases through \(K\) with \(g_0=2K+3\ge3L/2\); the largest \(K\) needed was 5. Reducing a larger \(g\) to \(g_0\) preserves admissibility: an odd cycle with one route whose parity disagrees with the cut loses exactly \(g-g_0\), while one with three or more such routes still has length at least \(3(g_0-L)\ge g_0\). The endpoint witnesses lift back by adding one fresh unit of color mass per shore at each increment of \(k\), preserving \(D\).

Diagonal imbalance is thus ruled out on the connected-cut subclass and showed no signal in the other tested caps. This does not settle Conjecture 1 in general.
