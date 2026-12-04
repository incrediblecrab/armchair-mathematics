REPORT:

No counterexample. All **50 single-vertex deletions** of \(H\), \(L\), and \(G14\) admit every bounded-face marking with independently chosen partially stellated polygon patches of arbitrary size on every rim edge, including bare edges.

| Requested core | Rim length | Bounded faces | Realizable untouched sets | Core maps sufficient | Marking/profile assignments covered |
|---|---:|---:|---:|---:|---:|
| \(H-7\) | 4 | 28 | 12,854 | 16 | 167,772,160,000 |
| \(L-4\) | 8 | 24 | 8,142 | 3 | 6,553,600,000,000 |
| \(G14-10\) | 6 | 18 | 1,016 | 1 | 4,096,000,000 |

The exact endpoint-mask computation left **five realizable profiles**: the bare edge, the unmarked triangle, the stellated triangle, and the unmarked quadrilateral with either diagonal. Closure was checked on all \(5^2\cdot2=50\) ordered joins. Dominance compared *pairs* of attainable neighbor-color sets for the same endpoint colors. Every retained profile accepts every ordered pair of distinct colors.

The decisive finding was that every marking admits a coloring with **unequal colors across every rim edge and every vertex already passing on the marked core**. Each patch therefore extends independently. At a rim vertex the actual open neighborhood is the union of its core and patch neighborhoods; the core already supplies three colors, so neither attachment can invalidate it.

For an explicit certificate on \(H-7\), take the nonrim edge cover
\[
\{(0,2),(0,5),(0,10),(1,11),(3,4),(6,15),(8,9),(12,13),(12,14),(16,17)\}.
\]
It meets each bounded face at most once. Flip just its edges incident to vertices untouched by the marking, then properly four-color the resulting planar graph. Each untouched vertex has three original neighbors forming a triangle after a flip. Every marked triangle stays rainbow, so giving its center the missing fourth color satisfies both the center and its corners. No rim edge was flipped.

Such covers certified 42 deletions; 49 core maps covered all 63,802 realizable untouched-set cases on the remaining eight. Altogether this certifies **85,418,885,120,000 labeled marking/profile assignments**, not a count of distinct graphs or colorings. The proposed obstruction is ruled out on these cores; the general conjecture remains open.
