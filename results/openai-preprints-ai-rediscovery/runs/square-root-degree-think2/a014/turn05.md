REPORT: Neither `answer_notP` nor `answer_P` was proved. Lean accepted `ElevenSelector.router_line`: for real functions \(v,h\) on eleven selectors with \(\deg v\le10\), \(\deg h\le5\), and \(|v|+|h|\le1\) pointwise,
\[
L(v)+a\,\mathbb Eh\le \frac{175}{128}+\frac{11}{16}a
\qquad (17/8\le a\le19/8).
\]
At the known quintic gain \(a=17/8\), the bound is \(181/64<3\). Thus the proposed eleven-selector construction cannot cross the degree-nine target, even without requiring Boolean outputs.

The separate claim that a real-valued pair attains this bound was **not** verified end to end. Its numerical identities passed; the only reported errors were two branches of `vNum_neg`, each left with a premise contradicting its sign hypothesis. Even a repaired attainment proof would not give a Boolean counterexample.

The missing object is a Boolean gate with \(L>\sqrt{\deg}\). For this construction, the next step is to screen selector counts starting at twelve: maximize \(L(v)+(17/8)\mathbb Eh\) over Hamming-layer averages with degree caps nine and four. Only where that relaxation exceeds \(3\) is it worth searching for actual tables with \((v(x),h(x))\in\{(\pm1,0),(0,\pm1)\}\).
