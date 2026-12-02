REPORT:

Neither proposed two-sheet lift family yields a counterexample for \(k=3\). The lifts have no \((3,3)\) vertex, but they fail **arc-minimality**. The sharp maxima are:

| Family | Maximum critical heavy orbits | Removable arcs even at the maximum |
|---|---:|---:|
| All strong completions of the specified forest and three-matching, with the restricted switches | 2 of 10 | 16 of 98 |
| All \(2^{37}\) normalized signings of the specified 50-arc base | 4 of 11 | 14 of 100 |

Each orbit contains two arcs exchanged by sheet swap. Every nonheavy arc is critical by degree.

**Restricted switches.** The base cut computation left 13 feasible separator choices covering just three heavy arcs. Of the 52 pairs of choices for different arcs, 31 had incompatible degree margins; for each of the other 21, even the union of all permitted arcs failed strong 3-connectivity. Thus at most one heavy orbit can inherit criticality from the base.

At most one more can become critical upstairs. For a base-removable arc, deleting it and the projections of two separator vertices leaves a strong base core. Its double cover either stays strong or splits into two strong sheets. In the split case, after relabeling sheets, every crossed arc except the tested arc must be covered by two directed stars: outgoing arcs at a deleted tail copy or incoming arcs at a deleted head copy. The class-interior enumeration forced constant sheet labels on each class, up to a flip confined to those stars. Opposite class labels required at least six stars; equal labels left only the switched heavy arc eligible. All 7,680 lifts of 256 sampled strong bases had only that one critical orbit; targeting base separators attained two.

**Unrestricted signings.** Exactly 137,438,918,809 normalized signings were strongly 3-connected; 34,663 were not. Among the strong signings, the counts with respectively \(0,1,2,3\) of the ten **base-removable** heavy orbits critical upstairs were \(137{,}438{,}655{,}642,\ 254{,}063,\ 9{,}031,\ 73\); none had more. Direct checks of all 73 top-class signings found that 28 also retained the base-critical orbit \(9\to3\), attaining four. An independent projected-core and disjoint-bypass parity sieve left only 198 signings to check directly for minimality; none passed.

**Reproducible maximizers.** Number the copies \(v+14s\), \(s\in\{0,1\}\). Bit \(v\) in row \(u\) denotes \(u\to v\); only listed arcs cross sheets. Both examples passed all **407** vertex-deletion sets. Each separator below was checked after deleting **only** the indicated lifted arc, not its sheet mate.

- **Restricted:** rows `[262,69,74,112,8232,1041,21,9219,8710,6280,4376,4768,2720,3392]`; cross `0→8, 4→13, 7→0`. Critical representatives and separators: \(7\to14:\{0,4\}\); \(9\to3:\{5,7\}\). For an explicit failure of minimality, \(10\to3\) has disjoint bypasses \(10\to4\to3\), \(10\to8\to2\to3\), and \(10\to12\to9\to3\).
- **Unrestricted:** rows `[74,137,266,37,42,14,3600,12545,13316,2136,2640,9376,549,4496]`; cross `7→0, 8→2, 11→5`. Critical representatives and separators: \(7\to14:\{8,11\}\); \(8\to16:\{7,11\}\); \(9\to3:\{4,11\}\); \(11\to19:\{7,8\}\). The arc \(6\to4\) has disjoint bypasses \(6\to9\to4\), \(6\to10\to4\), and \(6\to11\to13\to4\).

These are exclusions of the two proposed families, not a resolution of the general \(k\ge3\) question.
