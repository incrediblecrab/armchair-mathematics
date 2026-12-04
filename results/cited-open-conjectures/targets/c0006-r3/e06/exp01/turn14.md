REPORT:
No counterexample: **\(R_{\mathrm{ord}}(\mathrm{MC}_4,\mathrm{AP}_8)=25=\lceil(4-\tfrac12)(8-1)\rceil\).** The simultaneous peels, combined with exhaustive branching on vertex neighbourhoods, excluded all three remaining blue-edge totals on 25 vertices. This confirms Conjecture 4.13 at \((4,8)\), not in general.

Every vertex in an avoiding colouring has blue degree at least 10. With \(m\) blue edges, the total degree excess above 10 is \(2m-250\). For each row below, the computation tested the listed vertices in order: assuming the next vertex had degree exactly 10, it exhausted its possible oriented neighbourhoods and ruled out every branch. Thus each listed vertex would have to contribute at least one unit of excess.

| Blue edges \(m\) | Available excess | Vertices forced above degree 10, in proof order | Oriented branches ruled out |
|---:|---:|---|---:|
| 129 | 8 | 1, 12, 13, 25, 2, 14, 15, 3, 16 | 66,963 / 66,963 |
| 128 | 6 | 13, 12, 14, 15, 11, 16, 10 | 65,826 / 65,826 |
| 127 | 4 | 13, 12, 14, 15, 11 | 37,796 / 37,796 |

Each row forces **one more unit of excess than is available**. Branch coverage came from exhaustive enumeration; the surviving branches were closed by independently checked reverse unit propagation, not by treating solver timeouts as exclusions. No witness edge was fixed globally. For \(m=128,127\), the search used saturation only after excluding \(m+1\): recolouring a red edge blue cannot create a red cycle, so it must create a blue \(\mathrm{AP}_8\). The peel reconstruction also passed a separate proof check on 8 and 9 vertices: no \(\mathrm{AP}_8\)-free graph left a survivor under any of the 64 schedules.

The degree and peel bounds give \(125\le m\le129\); the research log supplies the earlier checked exclusions of 125 and 126. For the matching lower bound, I independently recounted the 24-vertex colouring below: **121 blue edges, zero red \(\mathrm{MC}_4\) on all 10,626 four-subsets, and zero blue \(\mathrm{AP}_8\) on all 735,471 eight-subsets.** Read pairs \(i<j\) lexicographically, four bits per hex digit, most significant bit first, retaining leading zeros; `1` means red.

`009ffe0dff487ffa402ffcfff489bffffe9007f1afe01fb5fe5fc0b02c3d167cb0000`
