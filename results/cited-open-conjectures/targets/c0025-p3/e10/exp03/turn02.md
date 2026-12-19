REPORT:

**\(E_7(2)\) on \(E_7(2)/P_7\) is not a counterexample.** The action has degree \(277{,}347{,}807\), and its exact derangement proportion is
\[
\delta=\frac{10579388060942947}{18646654693919175}>\frac12>\frac{89}{325}.
\]
The centralizer-orbit correction matters: testing only individual weights gives \(17761/26880\), an overestimate. The elements with semisimple part of order \(129\) contribute exactly \(2/43=6/129\), as predicted.

**Exact certificate.** Each entry below is \((c,d,m)=(|C_W(w)|,|T_w|,\text{number of missed torus elements})\). Each listed triple occurs once; the other 25 of the 60 Weyl classes have \(m=0\). Summing \(m/(cd)\) gives the fraction above.

```text
(9216,27,8)     (384,45,28)     (72,63,56)
(256,75,16)     (72,81,44)      (96,81,44)
(768,81,24)     (1296,81,56)    (32,85,64)
(20,99,94)      (30,99,96)      (48,105,72)
(24,117,104)    (14,127,126)    (14,129,128)
(48,135,88)     (64,135,84)     (32,153,100)
(18,171,170)    (24,189,168)    (288,189,56)
(30,217,180)    (256,225,96)    (216,243,140)
(288,243,152)   (3072,243,80)   (32,255,232)
(60,297,282)    (48,315,268)    (384,405,244)
(144,441,392)   (768,675,440)   (4320,729,476)
(46080,729,224) (2903040,2187,632)
```

To reproduce the test, generate \(W\) by coordinate permutations and reflection in \((1,1,1,1,-1,-1,-1,-1)/2\). For each class representative \(w\), enumerate \(T_w=(2w-I)^{-1}L/L\) on the coroot lattice \(L\). For each \(t\), join two of the 56 weights whenever a root reflection interchanges them and its root is trivial on \(t\). Count \(t\) as missed exactly when \(w\) preserves none of the resulting connected components **setwise**.

This tests fixed cosets, not just fixed weights: a stable component gives a rational parabolic containing \(t\), whose intersection with the connected centralizer of \(t\) contains a Sylow \(2\)-subgroup of its rational points. Thus every commuting unipotent part is covered by a centralizer conjugate. Conversely, without a stable component, no element with semisimple part \(t\) fixes a coset. The computation therefore excludes this action but does not settle Question 2.24 in general.
