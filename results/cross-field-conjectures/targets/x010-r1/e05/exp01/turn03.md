REPORT:

**No counterexample at \(\varepsilon=1/64\): \(L_S(P,14501/3776)=s_W(P,14501/3776)=11/2\).** The dictionary has 12 sites, 10 on the rails. Only six are needed: the four vertices and the two horizontal-axis crossings. No algebraic leaf root is needed.

The upper certificate is the nonnegative slack product on \(P\). Since (2.1) gives \(Eu=Ev=Euv=0\),
\[
0\le E[(v-2u+6)(5u+11-2v)]=66-10A-2B.
\]
Thus \(\min(A,B)\le 11/2\), with equality only on the rails.

**Exact dictionary design.** Order the vertices as \(L(z-\varepsilon^2),L(-1+3\varepsilon),R(2-\varepsilon),R(4+2\varepsilon)\). Their normalized, centered law with \(Euv=0\) has masses
\[
p=\left(
\frac{31073861376049152}{121409338148035375},
\frac{37852092126866688}{121409338148035375},
\frac{382369294566}{1142251433945},
\frac{557041929151}{5711257169725}
\right).
\]
Its moments satisfy \(5A_V+B_V=33\) and \(B_V=103133370750477/17857488066560>11/2\). At \(q=23/9\), set
\[
J_{ij}=p_ip_j\left[q+(q-1)\frac{u_i u_j}{A_V}+(q-\rho)\frac{v_i v_j}{B_V}\right].
\]
The smallest of the six bracketed factors is greater than \(1/1000\) by exact rational comparison, and substitution gives (2.1) at every vertex.

Mix this design with the axis pair \((-11/5,0),(3,0)\), whose masses are \(15/26,11/26\), conductance is \(165/676\), and moments are \((33/5,0)\). Give the vertex design weight
\[
t=\frac{11}{2B_V}=\frac{98216184366080}{103133370750477}.
\]
Both components satisfy \(5A+B=33\), so the mixture has **\(A=B=11/2\)** exactly.

The proposed old optimizer also survives the reset interpolation, with \(\theta=10725/10784\), but displacing its sites does not produce a gap: the vertex law and axis pair bracket the target on the same equality line. These six sites remain dictionary sites at every lower rate, so reset interpolation proves equality for this fixed polygon throughout \(1<\rho\le14501/3776\).
