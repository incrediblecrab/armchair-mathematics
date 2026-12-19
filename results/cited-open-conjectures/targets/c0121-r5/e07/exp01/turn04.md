REPORT:

**No counterexample.** In the specified seed \(T=(p_{03},p_{36},p_{06},p_{02},p_{35},p_{68},p_{69})\), every coordinate slice of \(p_{14}^a p_{48}^b p_{18}^c\) is log-concave and has interval support, hence is unimodal. An exact factorization proves this for **all** nonnegative powers, not just the tested ones. This rules out the proposed family in this seed; it does not settle seed independence in general.

The computation covered all 220 ordered positive triples of total degree at most 12 and all six permutations of \((1,D,2D)\) for each requested \(D\). The large-power maxima were computed over **all** slices by exact coefficient extraction. Every triple with positive flanks satisfied \(C^2>LR\); no slice had an internal zero or a descent followed by an ascent.

| Powers | Positive-flank triples in \(p_{03}\) (same count in \(p_{36}\)) | Positive-flank triples in \(p_{69}\) | Maximum \(LR/C^2\) in \(p_{69}\) |
|---|---:|---:|---:|
| \(a+b+c\le12\) | 3,415,984 | 1,025,596 | \(405/1792\) |
| \(D=8\) | 9,069,064 | 4,982,496 | \(2048/4563\) |
| \(D=16\) | 398,129,104 | 289,922,432 | \(589824/903125\) |
| \(D=32\) | 20,735,087,264 | 17,604,118,016 | \(2097152/2614689\) |

**All-powers certificate.** Write \(T=(x,y,z,u,v,w,t)\). Ptolemy gives
\[
M=\frac{w^{b+c}}{x^ay^bz^c}(1+A+AB)^a(1+B+BZ)^b(1+Z+ZA)^c,
\quad
A=\frac{z(1+x)}{yu},\quad B=\frac{x(1+y)}{zv},\quad Z=\frac{y(z+w)}{xwt}.
\]
Thus every nonempty \(x\)- or \(y\)-slice is a shifted, scaled binomial row: the exponents of \(u,v,t\) fix the powers of \(A,B,Z\). The grading \(\alpha_z+\alpha_w+\alpha_u-\alpha_v=b\) makes every slice in \(z,w,u,v\) empty or a singleton.

That leaves only \(t=p_{69}\). Treat \(A,B,Z\) as independent and let \(H_{ij}(Z)\) be the coefficient of \(A^iB^j\) in the three-factor product above. At fixed exponents
\[
(\alpha_x,\alpha_y,\alpha_z,\alpha_u,\alpha_v,\alpha_w)
=(X,Y,i-j-c+s,-i,-j,b+c-s),
\]
the entry at \(\alpha_t=-k\) is exactly
\[
[Z^k]H_{ij}(Z)\,
\binom{i}{X-j+k+a}\binom{j}{Y-k+i+b}\binom{k}{s},
\]
with out-of-range entries zero. The three binomial sequences in \(k\) are log-concave with interval support. So is the first factor: substituting \(B=V/(1+Z)\) and extracting \(A^i\) gives
\[
H_{ij}(Z)=(1+Z)^{c+j-i}
[S^{a+c-i}V^j](1+V)^b(S+1+Z+V)^a(S+Z)^c.
\]
The product inside the extraction is real stable: none of its linear factors vanishes when all variables have positive imaginary part. Coefficient extraction preserves stability or gives zero, by differentiation and specialization at zero. The power of \(1+Z\) only adds or cancels roots at \(-1\). Hence every nonzero \(H_{ij}\) has only real nonpositive roots, so its coefficients are log-concave with interval support. Taking the pointwise product proves both properties for the complete \(t\)-slice, including absent entries.

The rising maxima do not signal a failure. For all three tested \(D\), the maximum is attained at powers \((D,2D,1)\), fixed exponents \((3D/2-1,-D/2,-2D,-D-1,-3D,2D+1)\), and center \(\alpha_t=-D-1\). There \(H_{D+1,3D}(Z)=Z(1+Z)^{2D}\), and for every positive even \(D\) the exact ratio is
\[
\frac{LR}{C^2}
=\left(\frac D{D+1}\right)^2\frac D{D+4}
 \left(\frac{3D}{3D+2}\right)^2<1.
\]
It approaches equality from below, never crossing it.
