**The genus-23 five-mark sector cannot give a counterexample, and neither can the repeated-mark family at \(m=13,18,23\).** Two older constructions give denominator bounds that exclude them without computing their reduced fractions. For \((g,p)=(19,13)\), the same analysis gives a smaller witness search, but I do not have a witness or a deficit certificate. These are deductions from the constructions below, not results I recall the cited authors stating.

**1. Five marks: use the Liu–Xu \(n\)-point recursion before extracting any coefficient.** Let \(F_{g,n}(\mathbf x)\) be the ordinary generating polynomial whose coefficient of \(\prod x_i^{a_i}\) is the labelled intersection number. Write \(X=\sum x_i\) and \(k=2g+n-1\). In the unnormalized recursion, the genus-lowering term is \(X^3F_{g-1,n}/(12k)\); each splitting term is a product of two smaller functions times \(X_I^2X_J^2/(2kX)\). Division by \(X\) costs no prime factor: its Gauss valuation, the minimum valuation of its coefficients, is zero. Thus at \(p=5\) it suffices to count factors of \(5\) in the integers \(k\) along a recursion tree.

Between splits, \(s\) genus-lowering steps followed by a split give \(s+1\) consecutive values of \(k\) spaced by two. At most \(1+\lfloor s/5\rfloor\) are multiples of five. A one-point leaf of genus \(h\) contributes \(\lfloor h/5\rfloor\) first factors of five, by the one-point formula \(F_{h,1}=x^{3h-2}/(24^h h!)\). There are four splits, and all genus steps and leaf genera sum to 23. Thus at most \(4+\lfloor23/5\rfloor=8\) first factors occur.

There are at most two *additional* factors from multiples of 25. Indeed, the number of such hits below any node is at most \(\lfloor k/25\rfloor\): a genus step decreases \(k\) by two, and at a split the child indices sum to \(k-1\). The root has \(k=50\), and no index reaches 125. Hence **every coefficient of \(F_{23,5}\) has valuation at least \(-10\)**. This excludes the starting tuple and the whole sector, even from attaining \(-11\).

**2. Repeated marks: rescale the times in the Witten–Kontsevich string equation.** The useful older construction here is the KdV matrix-resolvent formula of Bertola–Dubrovin–Yang. In intersection-number times, put \(R_j=\Omega_{0,j-1}\), where \(\Omega_{a,b}=\partial_{t_a}\partial_{t_b}F\). With dispersion parameter set to one, the formula gives
\[
 (2a+1)!!(2b+1)!!\,\Omega_{a,b}
 \ \in\ \mathbb Z[1/2][u,u_x,u_{xx},\ldots].
\]
The integrality detail matters: the basic resolvent coefficients are obtained by dividing only by powers of two, and expanding the two-point trace formula's \((\lambda-\mu)^{-2}\) introduces only integer multipliers.

On the proposed slice the differentiated string equation is \(u=x+t_5R_5[u]+t_7R_7[u]\). The normalizers of \(R_5,R_7\) are \(9!!,13!!\), each with **one** factor of five. Consequently, after substituting \(t_5=5s_5,\ t_7=5s_7\), the string equation gives a 5-integral \(u\) by induction on total \(s\)-degree. The normalizer of \(\Omega_{3,4}\) is \(7!!\,9!!\), with two factors of five. Extracting \(s_5s_7^m\) and restoring labelled marks therefore gives
\[
 \nu_5(I_m)\ \ge\ \nu_5(m!)-(m+3).
\]
The dimension constraint selects exactly genus \(2m+4\), so setting dispersion to one did not mix genera in this coefficient. The bounds are **\(-14,-18,-22\)** at \(m=13,18,23\), respectively, versus excess thresholds strictly below \(-15,-20,-25\). These are bounds, not claimed exact valuations.

**3. Genus 19: try four marks at genus 18 first.** The Liu–Xu recursion gives the coefficientwise shortcut
\[
 13^3F_{19,4}\ \equiv\ 6X^3\,13^3F_{18,4}\pmod {13}.
\]
To see why, through genus 19 a one-point leaf costs a factor of 13 only from genus 13 onward. A two-point root hits multiples of 13 only at genera 6 and 19 (\(k=13,39\)); two factors in a two-point function thus require genus at least 19. A three-point root can hit only at genus 12 (\(k=26\)), when its children can have contributed at most one factor. Without that root hit, its one- and two-point children cannot supply three factors within the genus budget either. In particular, three points cost at most two factors, and at genus at most six they cost at most one.

It follows that neither a \(1+3\) nor a \(2+2\) split at \((19,4)\) can supply three factors. Only the genus-lowering term survives after scaling, and \(1/(12\cdot41)\equiv6\bmod13\). Thus it suffices to extract the leading nonzero monomial of \(13^3F_{18,4}\bmod13\), **if there is one**: in lexicographic order its exponent shifts by \(+3\) in the first variable at genus 19. A surviving genus-19 monomial cannot have an exponent zero or one, since string or dilaton would reduce it integrally to at most three marks. It would therefore be a witness under the stated definition of \(D_{19}\). Vanishing would exclude four marks, not certify a global deficit.
