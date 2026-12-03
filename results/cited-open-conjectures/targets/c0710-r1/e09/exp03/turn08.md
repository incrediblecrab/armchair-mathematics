REPORT:

No counterexample exists at \(N=70\) with \(5\nmid q\). The exact result is
\[
\max_{a,\,5\nmid q} Q(70;q,a)=13.
\]
The benchmark \(a=1,q=24\) attains 13 at indices \(0,1,2,5,7,12,15,22,26,35,40,51,57\).

Of the 825 translation-normalized six-hit unit-lane masks, good reduction at 5 eliminated 391, and further quartet tests eliminated 305, leaving 129. Joining these to divisible anchors 25 or 50 indices apart still left 2,032 and 1,444 relative placements, respectively. **Enforcing the second unit lane eliminated all of them by proof**, without an \(A/B\) height cutoff.

The decisive check used the unique \(c\bmod25\) with \(a+cq\equiv0\bmod25\). Every square index lies either at \(c\bmod25\) or in the two unit lanes \(c\pm r\bmod5\), where \(r=1\) or \(2\). For a quartet with normalized offsets \(0,u,v,w\), four positive square hits require a positive slope \(t\) giving a rational point on
\[
Y^2=(X+uv)(X+uw)(X+vw),\qquad X=uvw\,t.
\]
Exact 2-isogeny descent and torsion checks certified 337 primitive quartet shapes with no admissible positive slope. Just 97 of those shapes, together with the known bound \(Q(14)=6\) in each unit lane, excluded every 14-hit support in all 50 choices of \((c,r)\). A window containing zero has at most \(1+\lfloor\sqrt{69}\rfloor=9\) squares.

Thus there are **no bounded misses left unresolved** in this branch. Any counterexample at \(N=70\) must have \(5\mid q\); the unrestricted conjecture is not settled.
