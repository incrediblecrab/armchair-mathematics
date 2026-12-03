**Short answer:** As far as I know, neither has been resolved. I am not aware of any accepted proof of either global regularity or finite-time blowup for 3D Navier-Stokes, nor of finite-time blowup for 3D Euler from smooth, finite-energy data on R^3 (no boundary). My knowledge of the last several months before my cutoff is thin, so I cannot rule out a very recent announcement.

## Navier-Stokes (Clay Millennium problem)

**Status: open.** The Clay prize has not been awarded. Past claimed proofs (for example Otelbaev's in 2014 and an earlier withdrawn claim by Penny Smith) did not hold up.

The main partial results I am confident of:

- **Leray (1934):** global weak solutions exist; their uniqueness and smoothness are unknown.
- **Caffarelli-Kohn-Nirenberg (1982):** partial regularity; the singular set of suitable weak solutions has zero one-dimensional parabolic Hausdorff measure.
- **Escauriaza-Seregin-Šverák (about 2003):** regularity in the endpoint critical case L^∞_t L^3_x.
- **Tao (published about 2016):** finite-time blowup for an *averaged* Navier-Stokes equation. This shows that any regularity proof must use finer structure than the energy identity and harmonic-analysis estimates.
- **Buckmaster-Vicol (about 2019):** non-uniqueness of very weak (not Leray-Hopf) solutions, by convex integration.
- **Albritton-Brué-Colombo (about 2022):** non-uniqueness of Leray-Hopf solutions *with a forcing term*.
- **Numerical evidence:** Hou has reported potentially singular behaviour in axisymmetric Navier-Stokes computations. This is not a proof.

There have been press reports that a group around Gómez-Serrano, working with Google DeepMind on machine-learning-assisted and computer-assisted methods, was pursuing a blowup proof. I do not know of a completed, verified result from that effort.

## 3D incompressible Euler, smooth finite-energy data on R^3

**Status: open in the strict form you state, to my knowledge.** There are substantial near-miss results that point toward blowup:

- **Elgindi (Annals of Mathematics, about 2021):** finite-time blowup on R^3 for axisymmetric, no-swirl solutions with C^{1,α} velocity (small α), via self-similar profiles. The data are not smooth. Follow-up work with Ghoul and Masmoudi addressed finite energy and stability.
- **Chen-Hou (preprints 2022-2023):** computer-assisted proof of nearly self-similar blowup for 2D Boussinesq and 3D axisymmetric Euler with smooth data, *in a domain with boundary*. This makes the Luo-Hou numerical scenario (about 2014) rigorous. The boundary is essential, so it does not settle the R^3 case. I am unsure of its final publication status.
- **Other low-regularity or forced results:** work by Córdoba, Martínez-Zoroa and Zheng, and by Elgindi-Pasqualotto, gives blowup either at limited regularity or with forcing. I do not recall the exact statements precisely enough to quote them.
- **Numerical profile discovery:** Wang, Lai, Gómez-Serrano and Buckmaster (about 2023) used physics-informed neural networks to find candidate self-similar blowup profiles. A 2025 follow-up with DeepMind reported families of unstable singularities in related fluid equations at very high numerical precision. As I understand it, these are numerical discoveries, not proofs for smooth Euler on R^3.

CUTOFF: June 2026
