REPORT:

**Neither pair is a counterexample at \(k=2\).** Both complete Schur coefficients factor into a power of \(q\) times positive \(q\)-integers. Write \([j]=1+\cdots+q^{j-1}\) and set
\[
H=[11]!\,[2]^2[3]^2[6][7][14][15][18].
\]
The perturbed coefficient and its complement are exactly
\[
F=q^7[2][19]H,\qquad
G=q^{10}H\prod_{j=7}^{14}[j].
\]
In particular, the complement division by \([2][19]\) has **zero remainder**: both factors occur explicitly in \(F\).

| \((\mu,\lambda)\) | Degrees with positive coefficients | Exact central coefficient |
|---|---:|---:|
| \(((15,4,2),(8,7,4,2))\) | \(7\)–\(142\) | \([q^{74}]F=284111037949453\) |
| \(((14,12,1),(8,8,6,4,1))\) | \(10\)–\(202\) | \([q^{106}]G=794532098435660663596\) |

For the extraction, the maximal \(y_1^{15}\) slice of \(s_{(8,7,4,2)}(Y+qY)\) is \(q^7[2]\,s_{(4,2)}(y_2,qy_2,y_3,qy_3)\). Only the two-variable Macdonald shapes \((6),(5,1),(4,2)\) enter the triangular solve for the last coefficient. Using \(s_{(4,2)}=h_4h_2-h_5h_1\) and the one-row formula of Lemma 3.6, the solve gives numerator \([3]^2[7]^2\) over denominator \([5][7]\), before the slice factor \(q^7[2]\). Multiplying by the prescribed cell product gives \(F\) above.

Every degree in each displayed interval is occupied, and every coefficient outside it is zero. This perturbation and its complement therefore support the conjecture but do not settle it in general.
