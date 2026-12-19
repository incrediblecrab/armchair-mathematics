REPORT:
No counterexample occurs for \(1\le n\le100\). The exact scan tested all **21,058,700** pairs with \(5n<k\le(125n^2-25n+4)/2\): **21,058,699 coefficients were positive**, and the sole zero was \([q^7]P_1=0\). Together with the settled edge and reciprocity, this verifies the conjecture through \(n=100\), not for all \(n\).

The scan started from the defining product for \(P_1\) and used exact integer factor updates through each successive midpoint. For every \(n\), the reflected coefficient sum satisfied \((10n-1)(15n-1)P_n(1)=\binom{30n}{5n}\). The minimum over the scanned degrees increased strictly with \(n\), from \(0\) at \(n=1\) to \(6{,}932{,}554{,}599{,}926{,}799{,}446\) at \((n,k)=(100,501)\).
