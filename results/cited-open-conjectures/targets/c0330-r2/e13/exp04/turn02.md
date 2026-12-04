REPORT:

The \((s,k,n)=(10,8,32)\) false-twin lift cannot give a counterexample. Every saturated host in this family needs at least **182 core edges**, one more than the cap of 181. With eight twins, that gives at least \(182+8\cdot13=286\) edges, exactly the conjectured benchmark since \(\operatorname{sat}(22,P_8)=21\).

The exact count with a fixed planted \(K_{11}\) was **570,968,116,970,349,855,396,165,608,898** labeled cores under the cap in which every vertex outside \(S\) sees a \(K_{10}\) in \(S\). Of the 728 neighborhood types on \(S\), 644 fit the initial edge budget; **none** survived the following necessary repair test.

Write \(A\) for the planted \(K_{11}\) and \(S=A\cup\{b,c\}\). The clique \(A\) and ten forced incidences for each of the eleven vertices outside \(S\) account for 165 core edges. For \(v\in\{b,c\}\), let \(d_v=\deg_{G[S]}(v)\). If \(d_v<9\), choose a nonneighbor \(a\in A\). Repairing \(va\) requires a common \(K_{10}\) before addition, because every target edge lies in a \(K_{12}\). At most one member of that common clique is a twin, so \(v\) needs at least \(9-d_v\) neighbors in the core outside \(S\). Those incidences are extra: \(v\) lies in no \(K_{10}\) of \(S\), so none can count among the forced ten for any outside vertex.

Thus, writing \(x_+=\max(x,0)\),
\[
e(B)\ge 165+d_b+d_c-\mathbf1_{bc\in E}+(9-d_b)_++(9-d_c)_+
\ge 165+18-1=182.
\]
Every candidate therefore fails a necessary saturation condition before a full path search is needed. This rules out the specified lift, not the unrestricted conjecture.
