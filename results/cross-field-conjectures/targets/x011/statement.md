> Note that, for \(n > 2\), since the combined figure of merit is not necessarily bounded by the classical value \(C_d\), the possibility of sharing quantum advantage remains open.

- **Index convention:** “\([K] := \{1,\ldots,K\}\) for any positive integer \(K\).”
- **Random access code:** “Consider an \((n,d)\)-random access code (RAC), in which Alice receives a string \(x=x_1\cdots x_n\) drawn uniformly at random from \([d]^n\). The receiver receives the input \(y\) chosen uniformly from \([n]\) and must guess \(x_y\) correctly.”
- **Figure of merit:** “The average success probability for this task is then \(S(n,d)=\frac{1}{nd^n}\sum_{x,y}p(b=x_y\mid x,y).\)” (61)
- **Parallel strategy:** “After the preparation, Alice applies a channel \(\Lambda\in\mathcal C(\mathcal H_B,\mathcal H_{B_1}\otimes\mathcal H_{B_2}\otimes\cdots\otimes\mathcal H_{B_n})\) and sends system \(B_i\) to \(\mathrm{Bob}_i\), who measures \(M^i_{y_i}\in\mathcal M(\mathcal H_{B_i})\). We place no restriction on \(\Lambda\), but we require \(\dim\mathcal H_{B_i}=d\) for all \(i\), i.e. every party receives a system of the same dimension \(d\), equal to that of the system in the sequential scenario.”
- **Receiver scores and classical benchmark:** “We write \(S_i\) for the value of \(\mathrm{Bob}_i\) and \(S_C(n,d):=C_d(W)\).” “the classical bound \(C_d(W)\) is the maximum over all classical strategies with a \(d\)-level message and shared randomness.”
- **Combined score bound:** “In every parallel strategy for the \((n,d)\)-RAC, for all \(n\geq 2\) and \(d\geq 2\), \(S_1+S_2\leq 1+\frac{1}{d}\),” (68)
- **Simultaneous quantum advantage:** “\(S_1>S_C\) and \(S_2>S_C\)”
