REPORT:

**The reflected \((d,k,i)=(11,33,9)\) case is ruled out, including irrational \(t\).** Of 1,820 quotient tuples tested exactly, 15 made distance 9 beat both endpoints. Four had nonintegral layer sizes, and all 11 remaining tuples failed eigenvalue multiplicity. There is no realization target and no counterexample from this hypothesis.

For the double, reflection and the cosine recurrence give the exact score comparisons
\[
6600D(9,10)=201-(25t-324)^2,\qquad
1056D(9,11)=47289-121t^2.
\]
The first must be positive, so \(t<14\). The last-layer Hoffman bound gives \(c_5\le t\), leaving precisely the nondecreasing tuples \(1\le c_2\le c_3\le c_4\le c_5\le13\). For each tuple I isolated \(t\), the largest root of \(\det(tI+L)\), by rational Sturm bisection. The sign pairs for \((D(9,10),D(9,11))\) were \((-,-)\) for 1,443 tuples, \((-,+)\) for 362, and \((+,+)\) for 15. There were no ties.

The 11 integral-layer winners have short exact obstructions:

- **Nine** have \(\det(xI-L)=(x-33)f(x)\) with \(f\) an irreducible quintic. Its roots sum to \(-c_5\) and must have a common multiplicity \(m\). Thus \(\operatorname{tr}A=33-c_5m=0\), forcing \(|X|=1+5m\le166\). Yet \(k_2=1056/c_2>80\) and \(k_3=k_2(33-c_2)/c_3>k_2\), so the first four layers alone exceed 166 vertices.
- For \((c_2,c_3,c_4,c_5)=(1,2,2,3)\), the distance-polynomial recurrence gives \(p^3_{44}=(v_4(L))_{3,4}=43245/2\), not a vertex count.
- For \((1,1,2,8)\), all intersection numbers pass, but the required multiplicity of \(-8\) is \(4168832/7\), obtained as \(|X|H(-8)/F'(-8)\) with \(F=\det(xI-L)\) and \(H\) its layer-zero principal cofactor.

This supports the endpoint conjecture in the tested class; it does not prove it for general distance-regular graphs.
