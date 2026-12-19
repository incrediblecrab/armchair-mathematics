REPORT: No counterexample exists at \(p=23\). The fiber-size bounds reduced **185,928** unordered profiles to **two**, and the exact projected chord directions ruled out both before any lift was needed. Thus every nonplanar 23-point set in \(\mathbb F_{23}^3\) determines at least **24 directions**.

Using the no-collinear-triple exclusion from the research log, a largest line has size \(m\ge3\). For \(q=2\), the minimum of the stated lower bound was **25**. For \(q\ge3\), the inequality \(1+mq\le23\) leaves \(3\le m\le7\). Of the 185,928 profiles in that range, **1,270** passed the stated population bound. To sharpen it, I sorted the numbers of lifted directions over the outside quotient slopes. From a fixed exterior fiber of size \(b\), chords to distinct fibers of one ray have distinct quotient slopes; a target fiber of size \(w\) costs at least \(b+w-1\) lifts, and at most \(q-2\) target slopes can be occupied rays. I combined these bounds rank by rank with the planar bound on each noncollinear support of fibers of size at least \(t\). Only the following profiles remained:

| Off-axis fiber sizes on the five rays | Normalized prefixes tested | Minimum direction bound | Prefixes passing \(D\le23\) |
|---|---:|---:|---:|
| \((3,3),(3,3),(3,3),(1),(1)\) | 2,037,420 | 25 | 0 |
| \((3,3),(3,3),(2,2),(1,1),(1,1)\) | 2,037,420 | 26 | 0 |

The final obstruction is visible directly. Normalize two \((3,3)\) rays to have fibers at \((1,0),(t,0)\) and \((0,1),(0,u)\), with \(t,u\in\{2,\ldots,22\}\). The chords from \((0,1)\) to the two horizontal fibers already give **two distinct slopes**, each requiring **five** lifted directions. In the first profile the axis and occupied rays already cost 22 directions, with at least one more required outside; in the second they cost 21, with at least two required outside. Both budgets are therefore exhausted. Neither five-lift slope can be outside or on a light ray, and only **one** other occupied ray remains to absorb them.

The pruning hypothesis succeeds at \(p=23\): there are no surviving projected supports, not merely no successful choices of lift coordinates. This computation does not settle other primes.
