REPORT:

**The corner flip changes the attainable moments, but neither polygon is a counterexample.** At \(\rho=2\), the exact maximum raw \(B\) on the dictionary contacts \(U=1\) and \(D=1\) is \(81/64\) for \(t=1/8\) and \(465/236\) for \(t=1/2\). Both exceed \(1\). After vertical scaling by \(\sqrt{7/2}\), both polygons satisfy \(L_S=s_W=7/2\).

**Exact contacts.** Parameterize the two sides by ordinate \(y\): \(x_U(y)=(y-2,y)\) and \(x_D(y)=(2+y/2,y)\). Each contact list consists of the two endpoints below, \(y=0\), and the two listed interior leaf roots.

| \(t\) | Side | Endpoint ordinates | Interior leaf ordinates |
|---|---|---|---|
| \(1/8\) | \(U\) | \(-9/8,\ 11/16\) | \(3-\sqrt{1330}/10,\ 3-3\sqrt3/2\) |
| \(1/8\) | \(D\) | \(-9/8,\ 43/20\) | \((\sqrt{22465}-159)/32,\ (9\sqrt{201}-123)/16\) |
| \(1/2\) | \(U\) | \(-3/2,\ 7/8\) | \(3-\sqrt{355}/5,\ 3-\sqrt6\) |
| \(1/2\) | \(D\) | \(-3/2,\ 13/5\) | \((\sqrt{4729}-75)/16,\ (\sqrt{1185}-33)/4\) |

These use every actual vertex as a hub in \(K_h=(u-2h_u)v+uh_v\). At \(t=1/8\) the four endpoints are all the vertices. At \(t=1/2\) the fifth vertex is \((0,3/2)\); its roots on the two segments duplicate their lower endpoints.

**Certificate for the maxima.** Let \(v=k+mu\) join the two upper endpoints. On both contact segments,
\[
(v+1+t)(k+mu-v)\ge0.
\]
Since \(E[u]=E[v]=E[uv]=0\), this gives \(B\le(1+t)k\). The exact pairs \((m,k)\) are \((1/3,9/8)\) and \((23/59,155/118)\), respectively. The following four-vertex designs attain those bounds. Number the endpoints \(0,1,2,3\) in the order lower \(U\), upper \(U\), lower \(D\), upper \(D\). Conductances are in the order \(01,02,03,12,13,23\); all pairs were allowed.

| \(t\) | Masses \(p\) | Conductances \(J\) |
|---|---|---|
| \(1/8\) | \((190/2117,\ 164/377,\ 3562/9563,\ 175/1703)\) | \((58876/798109,\ 78064/20244871,\ 2590/124319,\ 7052/27521,\ 0,\ 1858010/16285789)\) |
| \(1/2\) | \((4/59,\ 528/1121,\ 16922/45961,\ 225/2419)\) | \((1936/30267,\ 0,\ 20/1593,\ 744568/2619777,\ 5720/3722841,\ 592270/5653203)\) |

Exact substitution gives unit total mass and both equations of (2.1) at every vertex. To see why this settles the conjecture test, every design in either raw polygon satisfies
\[
8-2A-B=8E[(1-U)(1-D)]\ge0.
\]
Equality holds on the two contact lines. The dictionary axis pair \((-2,0),(2,0)\), with equal masses and \(J=1/4\), also attains equality, at \((A,B)=(4,0)\). Mixing the corresponding vertex design with this pair, using vertex-design weight \(64/81\) or \(236/465\), gives exactly \((A,B)=(7/2,1)\). Vertical scaling preserves (2.1) and turns these into equal moments \(7/2\); the same inequality bounds the scaled minimum by \(7/2\). Thus the flip changes the maximum contact \(B\), but does not remove the target moment pair from the dictionary.
