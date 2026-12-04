REPORT: Neither `answer_P` nor `answer_notP` was proved. `SwirlPlateau.datum_admissible` compiled without `sorry`: the explicit compactly supported rotation-and-strain field `SwirlPlateau.datum a b` is admissible for every real \(a,b\).

`CircleCascade.torque_free_inward_pressure_sample` also compiled without `sorry`. Along a torque-free material path on \([0,T]\), let \(r\) be cylindrical radius, \(d=rr'\), and \(G\ne0\) the initial axial angular momentum. If \(\alpha>0\) and \(r(0)^2+\alpha T d(0)\le0\), then at some \(0<t<T\) the path is moving inward and
\[
r^3\partial_r p<G^2+(\alpha-1)d^2.
\]

For `datum 1 1`, the inner formula gives velocity \((-1,1,0)\) at \((1,0,0)\), so \(G=1\) and \(d(0)=-1\). Taking \(\alpha=T=1\) makes the missing estimate concrete: to refute \(P\) by this route, one must show that **every** putative global solution has a torque-free path from that point through time \(1\), and that \(r^3\partial_r p\ge1\) whenever the path moves inward before then. The next step is to control that pressure derivative along the evolving path; admissibility and the initial velocity calculation do not give the bound.
