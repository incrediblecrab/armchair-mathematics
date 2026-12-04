REPORT:

**The strengthened gain budget holds, and the exact comparisons exclude every remaining maximum degree.** Together with the minimal-counterexample reduction in the research log, this proves \(R\ge\mathrm{rad}\) except for paths of even order. No counterexample survives.

**Gain budget.** Strip one tip from each of the \(T\) tails of a putative minimal counterexample \(G\). If \(T>0\), the remaining graph is cyclic, satisfies the conjecture by minimality, and has radius at least \(\mathrm{rad}(G)-1\). Thus restoring all tips must gain strictly less than one in \(R\).

When a leaf is restored at a parent of resulting degree \(j\), the exact gain is
\[
g(j)+\frac{a(j)}{\sqrt j}
       \sum_{\text{old neighbors }w}\left(1-\frac1{\sqrt{d_w}}\right).
\]
For a one-edge tail, the \(c\) core neighbors each contribute at least \(\delta=1-1/\sqrt2\). Both \(g(j)\) and \(a(j)/\sqrt j=1/\sqrt{j-1}-1/\sqrt j\) decrease with \(j\). Since \(j\le d\), the final root degree, the gain is at least \(g(d)+\delta c\,a(d)/\sqrt d\), even when several tails share a root.

For a longer tail the restored parent has degree two. Here \(d\ge3\), and
\[
\frac{c\,a(d)}{\sqrt d}\le\frac{(d-1)a(d)}{\sqrt d}
=g(d)\sqrt{1-1/d}\le g(d).
\]
The exact rational enclosure gave \(g(2)-(1+\delta)g(3)>3283/10^6\), so the same gain bound holds. Summing gives
\[
\sum_{\rm tails}g(d)+\delta X<1,\qquad
X<\frac1{1+\delta}=\frac{4+\sqrt2}{7}.
\]
For \(T=0\) both bounds hold directly.

**Deletion estimate.** At a root with \(t\) tails, the incident core and tail weight sums satisfy \(U\ge c/\sqrt{zd}\) and \(V\le t/\sqrt d\). Thus \(a(d)(cV-tU)\le t u\,c\,a(d)/\sqrt d\), where \(u=1-1/\sqrt z\). Substitution into the log’s deletion identity gives precisely
\[
S\le KD+Tu^2+KuX.
\]

**Finite certificate.** For every integer \(3\le z\le35\), exact rational square-root enclosures verified
\[
F_z:=z-2-\lfloor\sqrt z+\sqrt{z-1}\rfloor u^2
             -K(z)u(4+\sqrt2)/7>0.
\]
On the requested range \(21\le z\le35\), the unique maximizing degree pair for \(K(z)\) was \((3,z)\) through \(z=26\), then \((4,z)\) through \(z=35\). The smallest slack was at \(z=21\):
\[
F_{21}=19-9u^2-\frac{4+\sqrt2}{7}u
                  \frac{24/\sqrt{63}-2}{A(3)+A(21)},\qquad
\frac{2564}{1000}\le F_{21}<\frac{2565}{1000},
\]
with \(u=1-1/\sqrt{21}\). The comparisons used integer square roots of \(10^{24}d\) to enclose each \(\sqrt d\) to width at most \(10^{-12}\); no floating-point sign decision was used.

**Unbounded certificate.** Since \(A(d)=g(d)^2/2\ge1/(8d)\), setting \(r=\sqrt{d/e}\) for \(d\le e\le z\) gives \(K(z)/z\le\max_{[0,1]}8r(1-r)^2/(1+r^2)\). With \(y=r-3/10\),
\[
11(1+r^2)-80r(1-r)^2
=\frac{23}{100}+y+(123-80r)y^2
\ge\frac{23}{100}-\frac1{172}=\frac{241}{1075}>0.
\]
Hence \(K(z)/z\le11/10\). For \(h=\sqrt z\ge6\), put \(x=h-6\) and \(q=11/[10(1+\delta)]<23/27\). Using \(u=1-1/h\), exact expansion gives
\[
h\bigl(h^2-2-2hu^2-qh^2u\bigr)>
\frac{4x^3}{27}+\frac{41x^2}{27}+\frac{38x}{9}+\frac23>0.
\]
As \(T\le\lfloor\sqrt z+\sqrt{z-1}\rfloor<2h\) and \(D<0\), this proves \(S<z-2\) for \(z\ge36\); the finite certificate gives the same conclusion below 36. But a minimal counterexample requires \(S=n-2R>b=n-2\mathrm{rad}\), whereas the spanning-tree bound gives \(b\ge z-2\). This is the contradiction.
