REPORT:
**The expanded-Fano hypothesis is ruled out for all 12 tested families.** For both marked placements, every \(a\in\{t,2t,32t\}\), and every integer \(b\ge t\), the dual Chow polynomial has **five distinct negative roots for \(t=2\)** and **eight for \(t=3\)**. This excludes the proposed counterexamples, not counterexamples to Conjecture 7.3 in general.

I enumerated flat occupation types using the 16-flat union rank oracle and weighted each subflat inclusion by its product of binomial coefficients in the gamma recursion. Writing \(z=b-t\), each coefficient of \(G_z(y)\) has degree at most \(t-1\) in \(z\): before a flag takes the whole \(b\)-class, its largest partial subset has at most \(t-1\) members. Interpolation used \(b=t,\ldots,2t-1\); the unused value \(b=2t\) agreed in every family.

| \(t\) | \(\deg_y G_z\) | Sturm variations for \(G_0(y)\) at \((-\infty,0)\) | Sturm variations for \(\operatorname{disc}_y G_z\) at \(z=(0,+\infty)\) |
|---|---:|---:|---:|
| 2 | 2 | \((2,0)\) | \((1,1)\) |
| 3 | 4 | \((4,0)\) | \((6,6)\) |

The leading coefficient, constant coefficient, and discriminant were positive at \(z=0\), and each had **zero positive real zeros** by exact Sturm count. Thus no gamma root can escape to infinity, cross zero, or collide anywhere on \(z\ge0\); there are no exceptional integer specializations. Each negative gamma root gives two distinct negative reciprocal roots of \(H^*\), with one additional root at \(-1\) for \(t=2\).

The placement does change the polynomial, not just the matroid description. For example, at \(t=2,\ a=4\), the exact difference is
\[
G_z^{\mathrm{basis}}(y)-G_z^{\mathrm{line}}(y)
=z(32+532y+576y^2).
\]
The dependence is visible for every \(b>2\), but it never changes the root count.
