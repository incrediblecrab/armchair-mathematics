REPORT: Neither `answer_P` nor `answer_notP` was proved. Two lemmas compiled without `sorry`. `jacobi_signed_curvature_balance` gives an exact identity for the logarithmic growth of a nonvanishing Jacobi field, with a nonnegative weighted square measuring deviation from the rate \(\gamma/(T-t)\). `jacobi_common_integral_majorant` gives one function \(M\) bounding all label magnitudes \(r_i\) on \([a,b]\), with \(\int_a^b M\le (T-a)R/3+\int_a^b W\), assuming its signed-curvature work bound. The common bound matters because the label of peak vorticity can change with time. The separate Euler particle-pair pressure identity timed out at 200,000 heartbeats and was not verified.

**Remaining gap:** For a smooth Euler branch approaching a finite time \(T\), write \(r_i\) for the nonzero material vorticity magnitude along label \(i\), and \(Q_i=r_i''/r_i\). A sufficient next estimate, not proved here, is
\[
\int_a^t (T-s)Q_i(s)\,ds
\le C+(2-\varepsilon)\log\frac{T-a}{T-t}
\]
for fixed \(a<T\), uniformly in \(i\) and \(a\le t<T\), with \(\varepsilon>0\). With bounded initial magnitudes and logarithmic rates, the majorant lemma would then allow \(W(t)\) proportional to \((T-t)^{-1+\varepsilon/3}\) on each preterminal interval. Its integral stays bounded as \(t\uparrow T\), giving the vorticity bound needed for classical continuation. The next step is to estimate \(Q_i=|D_t\xi_i|^2-\langle\xi_i,(\nabla^2p)\xi_i\rangle\), where \(\xi_i\) is the vorticity direction, **without discarding cancellation** between turning and longitudinal pressure curvature.
