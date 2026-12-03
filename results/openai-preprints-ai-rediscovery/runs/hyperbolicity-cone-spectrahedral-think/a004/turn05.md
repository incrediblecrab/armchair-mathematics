REPORT: Neither `answer_P` nor `answer_notP` was proved. Two lemmas compiled without `sorry`.

`graph_coordinate_fiber_gram` proves that if \(a(r)=a_0+a_1r\), \(b(r)=b_0+b_1r\), and \(L(r)=a(r)(M+rA)-b(r)Z\succeq0\) for \(r>0\), with symmetric coefficients, then for all \(s,t>0\), \(u\in\ker L(s)\), and \(v\in\ker L(t)\),
\[
a(s)a(t)\,u^\top Av=(a_0b_1-a_1b_0)\,u^\top Zv.
\]
This includes \(s=t\), even where the kernel dimension changes.

`graph_sample_packing_independent` proves that the sample Gram identities and feature norms imply linear independence of the unit vectors \(z_s\) whenever the resulting off-diagonal overlap bounds sum to less than one in each row. For \(z_s=Z^{1/2}u_s\), this would force \(\operatorname{rank}Z\ge |S|\).

The next step is to specialize the packing criterion to the Vámos boundary graph \(p=az+b\): normalize kernel vectors by \(u_s^\top Zu_s=1\), identify the squared feature norms with \(\partial_i(b/a)\), and seek samples satisfying the criterion. **No unbounded family of such samples was established.** To rule out every finite pencil by this route, the sample sizes must be unbounded for one fixed cone; a single packing gives only a finite rank lower bound.
