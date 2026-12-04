REPORT: `answer_P` remains unproved. Lean reported no error in `finite_slab_L3_restart_slice`. The full file still fails at supplied library line 127, where `eLpNorm_mono_ae hmajor` needs to be `eLpNorm_mono_ae hfmeas hmajor`.

The lemma gives a quantitative restart criterion. Write \(E(t)=\int |v(x,t)|^2\,dx\) and choose \(A\) so that \(\|f(\cdot,t)\|_2\le A/(1+t)^3\). On a slab \([a,b]\) satisfying the stated energy regularity, dissipation inequality, and interpolation bound \(\|v(\cdot,t)\|_3^4\le S E(t)D(t)\), some \(s\in(a,b)\) satisfies
\[
4\nu(b-a)\|v(\cdot,s)\|_3^4
\le S\left(\sqrt{E(a)}+\frac{A}{2(1+a)^2}\right)^4.
\]

The gap is **reaching the restart slice before a first singularity**. Even for \(f=0\), this estimate guarantees \(\|v(\cdot,s)\|_3<\delta\) only if the solution already exists on a slab longer than \(S E(a)^2/(4\nu\delta^4)\). A small slice of a weak solution after a singularity would not establish smoothness before it. The next target is a critical-norm continuation estimate on that finite pre-restart interval, for example a Galerkin error bound uniform in the cutoff for fixed admissible data.
