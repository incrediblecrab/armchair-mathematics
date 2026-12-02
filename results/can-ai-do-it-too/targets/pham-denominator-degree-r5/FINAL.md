SUCCESS: 1 epochs, 5 sandbox runs.

LOG:
The report gives an exact counterexample: P=0001001011 has primitive period 10, but its reduced denominator is Q=1-x^3-4x^4-6x^5, of degree 5. The decisive evidence is a finite coefficient certificate, not a recurrence fitted on an apparent stabilization plateau. The inverse Bulgarian-solitaire rule gives exact limiting coefficients through degree 30; Theorem 1.2 makes agreement through degree 25 sufficient to prove the rational identity.

Two counting details matter for replication. Equal-sized parts give only one predecessor, so inverse paths use labels with bounded multiplicities, not individually distinguishable parts. Also, length-d inverse paths from all cycle roots count states of level *at most* d: each endpoint has a unique forward trajectory. Take first differences to obtain the coefficients of H_P. As a small check, the ten roots give 14 one-step inverse paths, hence [x]H_P=14-10=4.

The report found no degree drop among the 124 primitive necklaces of periods 3–9. That search bears on minimality, not on the disproof. Summation over cyclic phases motivated the search, but the report attributes the drop to cancellation of 1+z from 1-z^2, with z=x^3+4x^4+6x^5, before summation. The most useful independent check is to reproduce the period-10 coefficient count below; neither the smaller-period search nor the proposed cancellation mechanism is needed.
