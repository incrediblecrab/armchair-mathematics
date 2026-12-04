REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean accepted `OddKernel.mobile_mass`: let \(V\) be the binary span of the incidence vectors of all sets \(S\) with \(\widehat f(S)\ne0\) and odd \(|S|\ge3\). Then, in every degree and arity,
\[
\sum_{i:\,e_i\notin V}|\widehat f(\{i\})|\le \tfrac74.
\]
The proof uses flips orthogonal to \(V\). Each such flip moves singleton mass at most one, and every coefficient it moves is a multiple of \(1/4\). Averaging over the flips gives mass strictly below two; integrality gives \(7/4\). Lean also verified `OddPalette.overlap_score_bound`, a weighted bound for substitutions that cancel each supported nonlinear odd character separately.

**The remaining gap is the singleton mass inside \(V\)**, which can contain every active singleton. The final block’s only error was a documentation comment immediately before `set_option`; moving it immediately before `theorem odd_mobile_fold` is the proposed repair, not a verified rerun. That lemma gives a fold of mass \(2L-2\), without increasing degree, when an invisible flip moves a positive singleton of an aligned antipodal gate with \(L>1\).

A concrete next target is to allow flips that do not annihilate every nonlinear term. For aligned antipodal \(f\), let \(R(m)\) be the **signed sum** of nonlinear coefficients whose masks meet the flip \(m\) oddly. Then \(\sum_{i\in m}\widehat f(\{i\})+R(m)=(f(\mathbf1)-f(\mathbf1^m))/2\le1\). A distribution moving each active coordinate with probability at least \(c/\sqrt d\) and satisfying \(\mathbb E R(m)\ge-K\), for absolute \(c>0,K\), would give the missing bound. No such distribution was established.
