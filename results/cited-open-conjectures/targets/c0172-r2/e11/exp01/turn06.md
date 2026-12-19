REPORT:
**No counterexample exists in the stated one-interior-vertex right-shore family, at any core order.** With the marked left shore fixed and shared nonseam edges forbidden, every independently marked right shore admits at least one of the 32 normalized left seam words. The bound is sharp: each of the 32 words is the *unique* common word for some right core of order 9.

**All-orders closure certificate.** Rooting at edge `01` gives the opposite boundary path `1,2,3,4,5,6,7`, followed by zero or more distinct private vertices, then `0`. The interval transfer retained simultaneous open-neighbor color masks for both endpoints and, while assembling the wheel, its hub. A marked triangle required three distinct corner colors; giving its guard the fourth color satisfied all three corners. Seam vertices were already satisfied by left guards. The hub was tested only after closing the rim.

For each interval and type, the computation retained inclusion-minimal tables. Every join is monotone under inclusion. A separate closure pass checked that **every** rule image contained a retained table:

| Interval type | Retained tables across intervals | Rule images checked |
|---|---:|---:|
| Bare edge | 10 | 10 |
| Nonempty triangulated polygon | 306 | 2,514 |
| One wheel sector | 507 | 632 |
| Chain of at least two sectors | 1,827 | 12,734 |
| One-hub disk | 468 | 10,366 |

The root frontier consisted of **32 distinct singleton intersections and no empty intersection**. All 32 representatives were rebuilt as guarded graphs and checked with the unrestricted open-neighborhood CNF. Across the 1,024 representative–word pairs, exactly 32 were SAT and 992 were UNSAT *conditional on the specified word*.

For a reproducible sharp example, take right boundary `012345670`, hub `h`, and faces `h12 h23 h34 456 h46 670 h60 h10`. Guard every face except `h10`. Against the specified left shore, its sole common word is `01010232`. Thus a right shore can exclude any chosen 31 words, but not all 32. This rules out the hypothesis, not counterexamples to Conjecture 1.4 in other families.
