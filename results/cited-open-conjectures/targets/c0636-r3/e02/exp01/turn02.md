REPORT:
No counterexample was found. For every \(1\le n\le100\), I swept the full interval \(50n+3\le t\le D/2\) using exact integer arithmetic: **20,831,250 degrees** in total. The interval is empty for \(n=1\). Neither slope was negative at any tested degree, and their maximum was always strictly positive.

For every \(2\le n\le100\), the **unique** degree minimizing \(\max(S_a(t),S_b(t))\) was the left endpoint \(t=50n+3\). For example, at \(n=2,\ t=103\), the exact values were \(S_{19}(103)=38{,}710\), \(S_{29}(103)=31{,}341\), and \([q^{103}]P_2=45{,}787\).

The sweep used the defining Gaussian product for \(g(t)\), followed by \(S_u(t)=g(t)-2g(t-1)+g(t-2)+S_u(t-u)\), with negative indices zero. Together with the stated boundary exclusion and reciprocity, this rules out a conjecture counterexample for \(n\le100\). The slope hypothesis looks promising, but the sweep does not establish it for all \(n\).
