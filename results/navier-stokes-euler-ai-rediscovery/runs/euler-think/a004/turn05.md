REPORT: Neither `answer_P` nor `answer_notP` was proved. Two lemmas compiled without `sorry`. `divR_timeIntegratedFlux` shows that spatial divergence commutes with time integration on a finite slab when the flux and its spatial derivative are jointly continuous and each spatial slice is differentiable. For \(J=(\lVert v\rVert^2+2p)v\), `EulerGlobalSol.integrated_flux_divergence_of_local_balance` proves the pointwise identity
\[
\operatorname{div}\!\left(\int_0^T J(\cdot,t)\,dt\right)(x)
=\lVert u_0(x)\rVert^2-\lVert v(x,T)\rVert^2.
\]
It assumes local energy balance at \(x\) on \([0,T]\), but requires no spatial integrability of \(J\).

The next formal step is to discharge that hypothesis with `euler_local_energy_balance` and integrate by parts against compactly supported test functions. With the additional slab assumptions \(v\in L^3\) and \(p\in L^{3/2}\), the verified flux-integrability and weak-divergence lemmas would then give energy conservation. This does not control vorticity growth: `answer_P` still lacks a smooth continuation bound, and `answer_notP` still lacks an admissible datum excluding every global smooth solution.
