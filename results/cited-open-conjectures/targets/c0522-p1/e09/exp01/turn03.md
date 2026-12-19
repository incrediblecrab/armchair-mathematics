REPORT:
Both singleton-pair roots are excluded at \((k,\nu)=(6,24)\) under the hypothesis that every outsider has at least two \(H=\overline G\) contacts in \(W\). The deletion witnesses for the low-contact edges \(pt\) alone are incompatible. No candidate survives to the matching-count test. This rules out the proposed branch, not a counterexample elsewhere.

**\(3+5\) root.** The 14 outsiders have exactly two contacts each: they need 28 incidences, and only 28 are available. A witness forcing \(pt\) excludes \(q\), since swapping the twins’ matching partners would avoid \(pt\). For a Tutte barrier of size one or two, the nonendpoint odd parts lie among the two contacts, so one is a singleton requiring at least ten \(H\)-neighbors counting \(q\). A larger barrier needs more than two contacts. With no barrier, a singleton \(t\)-side overloads \(t\); a three-vertex \(t\)-side makes its two rows see nine opposite vertices plus \(q\); a larger \(t\)-side makes an opposite outsider see at least four rows. The enumeration confirmed **zero templates**.

**\(1+7\) root.** The eight row capacities for outsider contacts are \((1,7,6,6,6,6,6,6)\), totaling 44. Call a target *special* if it sees the capacity-one row. The local enumeration retained 26 template orbits for two-contact targets and 14 for three-contact targets, all with empty barrier. Each requires \(s\) outsider companions adjacent in \(H\) to \(t\) and to every row of a set \(F\). The surviving requirements were:

| Target contacts | Ordinary \((|F|,s)\) | Special \((|F|,s)\) |
|---|---|---|
| 2 | \((4,6),(6,4)\) | \((4,6),(4,5),(4,4),(6,4),(6,3)\) |
| 3 | \((4,6)\) | \((4,6),(4,5),(6,3)\) |

The decisive check was **sharing the budgets across targets**. There are 35 ordinary four-row masks and seven six-row masks. Testing every ordered pair and every companion overlap against the row capacities and the 44-incidence limit left only 35 identical four-row masks sharing all six companions, and seven identical six-row masks sharing all four. Thus all ordinary low-contact targets must use the same companions.

Of 631 sorted contact-size profiles, just one branch passed the ordinary-target checks: six outsiders have two contacts, eight have four, and one two-contact target is special. The five ordinary targets require the same six four-contact companions. Each companion is saturated at \(H\)-degree \(4+5=9\), so none can also serve the special target. Only two unused four-contact outsiders remain and none has six contacts; the special target needs at least four of the former or three of the latter. **Zero branches remain.**
