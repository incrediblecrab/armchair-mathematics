REPORT:

**No counterexample found.** A single shared witness can lower \(R\) while raising the radius, and **nine is the smallest witness degree for which this is possible**. But every tested graph exhibiting that mechanism still had \(R-\mathrm{rad}>16\).

**Exact construction.** Join a root \(x\) to a hub \(z\), and attach a six-edge path at \(x\). Join \(k\) supports \(s_i\) to \(z\). For each \(i\), add \(t_i\) distinct vertices adjacent exactly to \(x\) and \(s_i\). Finally add one witness adjacent exactly to all \(k\) supports. The supports have pairwise distance two. The radius rises from **4 to 5**: the path tip is initially eight edges from a support and finally nine from the witness, while the path vertex two steps from \(x\) has eccentricity four and then five.

Let \(T=\sum_i t_i\), and let \(b=0,1\) indicate absence or presence of the witness. Grouping edges by their endpoint degrees gives exactly
\[
R_b=2+\frac1{\sqrt2}+\frac{T+1}{\sqrt{2(T+2)}}+
\frac1{\sqrt{(k+1)(T+2)}}+
\sum_i\frac{t_i/\sqrt2+1/\sqrt{k+1}+b/\sqrt{k}}{\sqrt{t_i+1+b}}.
\]
Integer square-root bounds give the following strict rational intervals:

| \(k\) | Satellite counts \(t_i\) | Final order | \(R_1-R_0\) | \(R_1-5\) |
|---:|---|---:|---:|---:|
| 9 | one 12, eight 13s | 134 | \((-0.000544,-0.000543)\) | \((28.12310,28.12311)\) |
| 15 | fourteen 2s, one 3 | 55 | \((-0.004495,-0.004494)\) | \((16.32239,16.32240)\) |

**Why nine is sharp.** For a single witness to displace an old center \(c\), every support must be at distance \(\mathrm{rad}(H)\) from \(c\). Thus no support has an old leaf neighbor: that leaf would be farther still. At a support of old degree \(d\), the sum of its neighbors’ inverse square-root degrees is therefore at most \(d/\sqrt2\). Charging the loss on old edges separately at each changed endpoint *overestimates* that loss. After multiplication by \(\sqrt{d+1}\), the loss charged at this support is at most
\[
\frac{d}{\sqrt2}\bigl(\sqrt{1+1/d}-1\bigr)
=\frac1{\sqrt2(1+\sqrt{1+1/d})}<\frac1{\sqrt8}.
\]
The new incident edge contributes \(1/\sqrt{k}\) on the same scale. Hence \(k\le8\) strictly **increases** \(R\); the first table row realizes the opposite sign at \(k=9\).

**Search outcome.** All **1,074,239** radius-raising one- and two-witness configurations in the small-block searches had positive gap. The smallest gap at final cycle rank at least five was \((3\sqrt2-1)/4\). To rebuild it, take \(K_4-uv\), attach a six-edge tail at \(u\), a leaf at \(v\), and one vertex adjacent to all four original vertices. Its radius is 5; its edge-degree products \(2,4,8,16\) have multiplicities \(1,5,1,9\).

The exclusions also went beyond bounded enumeration. Allowing **arbitrarily many** overlapping, repeated, or redundant witnesses, exact lower bounds ruled out every radius-raising extension with a shared witness on the 28,507 tested block-extension, subdivision, and large-support core configurations. For paths of at least seven completely joined consecutive independent bags, with sizes \(1\) through \(10\) and at least one nonsingleton bag, the certified gap was at least \(270055607/10^9\) at every length. Thus the negative attachment cost is real, but the evidence favors \(R\ge\mathrm{rad}\) outside even paths; it is not a general proof.
