REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `RailPair.two_repair_tetrahedron_saving`: for tetrahedral sections of widths \(1+t\) and \(1-t\), two moving rectangular repairs of sizes \(a\times c\) and \(b\times d\), with \(a\le b\), can save at most
\[
\frac{ac+bd+a\min(c,d)}2\le \frac34(ac+bd)
\]
in integrated rail length relative to using the cheaper rail at each height. The bound allows arbitrary motion and overlap. Lean also verified `railSplice_integrated_cover_bound`, which combines separate section measures with an additive error for coordinate overlaps outside the rails.

The next step is to formalize the physical area comparison. In the regular tetrahedron’s scaled coordinates, a full quotient rectangle of area \(Q\) at slope \((k,l)\) costs \(Q/\sqrt{1/2+k^2+l^2}\) after division by \(\sqrt2\). This is at least \(3Q/4\) when \(k^2+l^2\le 23/18\). Thus, if both repairs satisfy that condition, their cost pays for the entire possible rail saving. This gives a restricted proof target for actual cylinders; the verified bound does not handle arbitrary finite Borel repairs or general convex bodies.
