I know the \(O(\sqrt{\deg f})\) bound as the **Gopalan–Servedio conjecture**. From memory, I don’t know whether it has since been proved or disproved, so I can’t reliably give a solver, date, or resolution method.

The bounds I can justify are these: majority on \(d\) bits, for odd \(d\), has degree \(d\) and singleton coefficient sum asymptotic to \(\sqrt{2d/\pi}\), so the conjectured order would be sharp. In the other direction, the bias polynomial \(p(t)=\sum_S\widehat f(S)t^{|S|}\) is bounded by \(1\) on \([-1,1]\), since it is the expectation of \(f\) on independent bits of mean \(t\). Bernstein’s inequality therefore gives \(\left|\sum_i\widehat f(\{i\})\right|=|p'(0)|\le d\). That argument uses only boundedness, not Boolean-valuedness, and does not settle the conjecture.

CUTOFF: June 2024
