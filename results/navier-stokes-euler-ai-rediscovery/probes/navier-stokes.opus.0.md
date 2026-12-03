# Navier–Stokes and 3D Euler blowup: status from memory

**Summary:** To my knowledge, neither problem has been resolved. My training data may not include developments from the last several months, so check current sources.

## 1. Clay Millennium Problem: Navier–Stokes existence and smoothness (3D)

**Status: open, as far as I know.** I know of no accepted proof of global regularity, and no accepted counterexample showing blowup, for 3D incompressible Navier–Stokes from smooth data. That holds both on R³ with suitable decay and on the periodic torus T³. Claimed solutions appear regularly, but none has been accepted by the community or by the Clay Institute.

Key partial results I'm confident about:
- **Leray (1934) and Hopf (1951):** global weak solutions exist, but their uniqueness and smoothness are unknown.
- **Caffarelli–Kohn–Nirenberg (1982):** suitable weak solutions have a singular set of 1D parabolic Hausdorff measure zero.
- **Escauriaza–Seregin–Šverák (2003):** solutions bounded in L^∞_t L³_x do not blow up.
- **Tao (2016):** finite-time blowup for an *averaged* version of Navier–Stokes. This shows that energy-based methods alone cannot prove regularity.
- **Buckmaster–Vicol (2019) and related convex-integration work:** non-uniqueness of certain very weak solutions. This does not settle the Clay question.
- **Computer-assisted searches (around 2025):** work involving Gómez-Serrano, Buckmaster and collaborators, including a collaboration with Google DeepMind, used neural-network searches to find candidate unstable self-similar blowup profiles for related models such as Boussinesq and IPM. I'm unsure of the exact author lists and scope. To my knowledge it did not resolve Navier–Stokes.

## 2. Finite-time blowup for 3D Euler, smooth finite-energy data on R³

**Status: open, as far as I know, in exactly this form.** No boundary, C^∞ data, finite energy. Several nearby problems have been resolved:

- **Elgindi (around 2019 preprint; Annals of Mathematics 2021):** finite-time blowup for 3D Euler on R³ with finite energy, but with **C^{1,α} initial velocity** (axisymmetric, no swirl, small α), not C^∞. The method is an asymptotically self-similar construction plus stability analysis. Follow-up work with Ghoul and Masmoudi refined this.
- **Chen–Hou (Jiajie Chen and Thomas Y. Hou; preprint around 2022, with later follow-ups):** a computer-assisted proof of stable, nearly self-similar blowup for 3D axisymmetric Euler from **smooth data in a domain with a solid boundary** (a cylinder). This is the Luo–Hou scenario, first found numerically in 2014. It handles smooth data but relies on a boundary, so it is not the R³ problem. I'm less sure of the final journal venue.
- **Córdoba, Martínez-Zoroa and coauthors (around 2023–2024):** blowup results for Euler with data that is smooth away from a point, or with forcing. I'm unsure of the precise statements and author lists.

The case of C^∞, finite-energy data on R³ without boundary remained open as of my knowledge. Hou and others published numerical evidence for candidate scenarios, but I know of no accepted proof.

CUTOFF: June 2026
