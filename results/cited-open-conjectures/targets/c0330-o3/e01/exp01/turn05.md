REPORT:

**No counterexample exists at either prescribed boundary.** The anchored search gives, for every \(s\ge4\),
\[
\operatorname{sat}(s+5,K_s\vee P_4)=\binom{s}{2}+5s+4,\qquad
\operatorname{sat}(s+10,K_s\vee P_6)=\binom{s}{2}+10s+9.
\]
The counterexample hypothesis is ruled out for these two \((k,m)\), not for the conjecture as a whole.

The search independently computed \(\operatorname{sat}(5,P_4)=4\) and \(\operatorname{sat}(10,P_6)=9\) under the missing-edge definition. A smallest-\(s\) counterexample at either boundary has no universal vertex: deleting one preserves saturation for \(s-1\) and subtracts \(n-1\) from both sides, with \(s=3\) covered by Theorem 1.2. Writing \(F=\overline G\), the common-\(s\)-clique requirement for every missing pair then gives \(\Delta(F)\le m-2\).

- **\(P_4,\ m=5\).** Strict savings require at least seven missing edges. An anchored witness permits exactly seven: the marked edge, all three path chords, and three edges incident to the unused vertex. Only \(s=4,5\) remain. The enumeration produced 52 fixed-label hosts for \(s=4\) and 10 for \(s=5\). In **every** host, \(L_4(G)=\min_e L_4(G+e)=s-1\). None was saturated.
- **\(P_6,\ m=10\).** Strict savings require at least 37 missing edges. An anchor permits at most \(1+10+4\Delta(F)\), so only \(\Delta(F)=7,8\) remain. For degree 8, all 1,524 retained rooted representations failed on a missing edge incident to the root. For degree 7, the enumeration produced 5,135, 284,521, and 5,723,381 anchored templates with 39, 38, and 37 missing edges, respectively. Every template failed a necessary repair condition: for some missing edge among the ten noncenter vertices, no choice of four unused vertices allowed the residual complement degrees required by a six-vertex path part. Thus none could be saturated, regardless of the center neighborhoods.

**Sharpness check.** Explicit hosts attaining the bounds are \(K_s\vee(K_2\cup K_3)\) and \(K_s\vee T\), where \(T\) has a root with three children, each with two leaves. For \(s=4,5\), direct computation gave \(L_k(G)=s-1\) and \(L_k(G+e)=s\) for **every** missing edge: all 6 additions in the first construction and all 36 in the second.
