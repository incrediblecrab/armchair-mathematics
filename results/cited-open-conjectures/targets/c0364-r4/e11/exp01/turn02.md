REPORT:

No common integral hive subtraction from this seed gives a scale-two counterexample. Every subtraction retaining exactly three base hives retains **exactly six** doubled hives, not the seven needed to refute both proposed laws.

Exhaustive enumeration gave 4 base hives and 10 doubled hives. Comparing all rhombus slacks, only one coordinate can exclude one base hive while retaining the other three. Writing \(a_{r,k}\) for the number of letters \(k\) in row \(r\), that slack is
\[
s=\lambda_3-\lambda_4+a_{3,1}-a_{4,1}-a_{4,2}.
\]
Its four base values are \(2,1,1,0\), so the subtracted hive must have \(s(G)=1\). Exactly 6 of the 10 doubled hives have \(s\ge2\). All six must survive: they are the six distinct pair sums, including repetitions, of the three retained base hives.

An attaining \(G\) has boundary \(((1,1,1),(1,1,1,1,1),(2,2,1,1,1,1))\) and skew rows \(1/2/\varnothing/3/4/5/\varnothing/\varnothing\). Its residual boundary is
\[
b-\partial G=((6,4,3,3,3,3,1,0),(5,5,4,1,1),(10,8,4,4,4,4,3,2)).
\]
Direct LR tableau enumeration on this residual gave \((H(1),H(2))=(3,6)\). This excludes the proposed route from this seed; it does not settle the general conjecture.
