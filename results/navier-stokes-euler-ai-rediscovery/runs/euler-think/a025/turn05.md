REPORT: Neither `answer_notP` nor `answer_P` was proved. No admissible initial velocity was shown to exclude every `EulerGlobalSol`.

Three lemmas compiled without `sorry`:

- `marked_cutoff_mass_comparison`: If the marked cutoff mass satisfies the stated flux identity and \(M(a)=0\), then \(M(b)\le 2E L^2(b-a)^2\), where \(L\) bounds the cutoff gradient and \(E\) bounds kinetic energy.
- `backward_stopped_displacement`: If the active material paths push label measure to at most spatial volume, then \(\int |x_y(T)-x_y(\sigma_y)|^2/(T-\sigma_y)\,d\mu(y)\le ET\), even when the stopping time depends on the label.
- `initial_time_reached_of_stopped_action`: For paths with a common terminal position per label, suppose each radius-\(n\) truncation stops either at time zero or at distance at least \(n\) from the origin. A uniform bound on the displacement integral implies that almost every label reaches time zero for arbitrarily large \(n\).

The next step is to construct these measurable stopped paths from `EulerGlobalSol` and prove the active-label volume bound using local flow injectivity and the unit Jacobian from incompressibility. That would give backward access to the initial data for almost every terminal label at each fixed \(T\). It would not yet refute `P`: for the compact spinning-strain datum, no positive-time pressure estimate forces collapse in every putative global solution.
