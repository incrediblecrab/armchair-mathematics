REPORT:
**No counterexample.** Among **33,640,110** oriented single-hole tests on frames of at most 12 vertices, **zero rejected \(m=2\)** and **zero rejected \(m=3\)**. By the guarded-path parity relation, every tested frame therefore accepts every length \(m\ge2\).

The census covered every simple-boundary near-triangulation on 4–12 vertices: deleting a marked vertex from a sphere triangulation recovers the disk, and conversely coning the outer cycle recovers the sphere. The search tested both choices of poles at every eligible interior edge of 752,181 marked disks, counting symmetry repetitions. A separate 25,656 rooted-block check verified that attaching blocks at cut vertices within the same size bound cannot create a rejection.

Here is the exact corner table. In cyclic order \((a,x,b,y)\), let \(A=0101,\ B=0102,\ C=0121,\ D=0123\). Up to color permutation, these are all tuples in which both endpoints avoid both pole colors. A tuple was accepted exactly when the coloring extended to satisfy every noncorner vertex’s **open** neighborhood, without imposing properness.

| Exact set of accepted tuples | ABC | BD | ABD | CD | ACD | BCD | ABCD |
|---|---:|---:|---:|---:|---:|---:|---:|
| Oriented holes | 148,066 | 1,816,118 | 8,868 | 1,816,118 | 8,868 | 44,308 | 29,797,764 |

The decisive case is **CD**. These were the only frames that forced distinct pole colors, yet every one admitted **both** equal endpoints (\(C\), even length) and distinct endpoints (\(D\), odd length). The smallest example is the wheel with rim \(0,1,2,3\) and hub \(4\): delete \(4\!-\!0\) and take corners \((1,4,3,0)\). The lone noncorner \(2\) must see three colors on \(\{1,3,4\}\); the exact extension counts for \(A,B,C,D\) are \(0,0,4,4\).

The multiple-fill search also found no rejection in **205,389,435** specifications across fan, grid, and annular frames. The guarded-path obstruction is **ruled out for the single-hole census**. This supports Conjecture 1.4 within the tested scope, but does not prove it in general.
