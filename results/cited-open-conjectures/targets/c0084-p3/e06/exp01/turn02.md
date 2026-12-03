REPORT:

**No counterexample exists for the branch-node maximal parabolic \(J=S\setminus\{s_{n-2}\}\) in \(D_6,D_7,D_8\).** The exhaustive search found 143 pairs \((x,w)\) with zero defect at \(x\) and positive defect somewhere in \([x,w]\). In every pair, restricting to \(M_J\) removed some positive upward reflection neighbors but left **exactly one**, and it was a Bruhat cover.

| Type | Tops | Comparable pairs | Zero-defect starts | Zero starts with a positive witness | Of these, no positive simple-left detector |
|---|---:|---:|---:|---:|---:|
| \(D_6\) | 240 | 18,752 | 8,649 | 12 | 4 |
| \(D_7\) | 672 | 135,018 | 47,195 | 34 | 12 |
| \(D_8\) | 1,792 | 896,580 | 237,447 | 97 | 34 |

Both endpoints varied independently. For \(w=w_0a,\ x=w_0b\), the degree count included **every** reflection \(t\) satisfying \(a\le\pi(tb)\); the detector test additionally required \(tb<b\) and \(tb=\pi(tb)\). Lemma 6.1 makes the witness search exhaustive because lifting a witness to its maximal coset representative preserves its defect and keeps it in \([x,w]\).

**Closest miss:** In \(D_6\), take \(J=\{1,2,3,5,6\}\) and signed-image windows
\[
w=(-1,-2,-3,-5,-4,-6),\quad x=(-1,-4,3,2,-5,-6),\quad z=(-1,-2,-5,-6,-3,-4).
\]
An independent full-group Bruhat recount using all 30 reflections gave \(x\le z\le w\) and \(d_w(x)=\ell(w)=29<d_w(z)=30\). Of eight positive upward neighbors of \(x\), seven were ineligible. The only two upward neighbors in \(M_J\cap I_w\) were \((-1,-3,4,2,-5,-6)\), of degree 29, and \((-1,-4,5,2,-3,-6)\), of degree 30. The latter is the surviving cover, labeled on the left by \(s_{e_3-e_5}\), a nonsimple reflection.

This rules out the proposed counterexample family in all three ranks, not a counterexample to the general assertion elsewhere.
