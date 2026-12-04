REPORT: Neither `answer_notP` nor `answer_P` is proved. Lean reported no error in `admissible_force_residual_circulation_bound`. The full file still fails at library line 127: `eLpNorm_mono_ae hmajor` omits a measurability argument.

The lemma shows that if the momentum residual \(R=\partial_t v+(v\cdot\nabla)v-\nu\Delta v\) equals \(f-\nabla p\) for an admissible force, then every closed \(C^1\) loop \(\eta\) satisfies
\[
\left|\oint_{a+r\eta}R(x,t)\cdot dx\right|
\le C r^2\int_0^1\|\eta(s)\|\,\|\eta'(s)\|\,ds,
\]
with \(C\) depending only on \(f\), uniformly in center \(a\), radius \(r>0\), and time \(t\ge0\).

For a proposed shrinking singular core, the next test is to compute the circulation of its rescaled residual \(r^3R(a+r\,\cdot,t)\) on a fixed loop. It must be \(O(r^4)\); a larger term rules out the candidate regardless of pressure. Passing this test would not prove breakdown. No admissible initial velocity and force have been exhibited for which every global smooth solution is excluded.
