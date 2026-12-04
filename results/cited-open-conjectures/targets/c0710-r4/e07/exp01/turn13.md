```python
from itertools import combinations
from math import gcd, isqrt
from collections import Counter

# For the five-pattern covering 1,654 unresolved positioned masks, test
# whether the best genus-two rank bounds from turn 7 are genuinely 2,
# rather than loose bounds hiding a rank-0 or rank-1 Chabauty opportunity.
S = (0,1,4,12,13)
G = ((1,2,-11),(9,-6,-11),(3,-30,11),(3,-18,11))
cases = [
    ((1,3),    (0,2,3), 1),
    ((22,-33), (0,2,3), 22),
    ((-2,-1),  (1,2,3), -2),
    ((-11,11), (1,2,3), -11),
]

def square(n):
    return n >= 0 and isqrt(n)**2 == n

def val(P,u,v):
    a,b,c=P
    return a*u*u+b*u*v+c*v*v

def resultant(P,Q):
    a,b,c=P
    d,e,f=Q
    return (a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)

def discriminant(P):
    a,b,c=P
    return b*b-4*a*c

support=(2,3,11,13)
def squareclass(n):
    assert n
    sign = int(n<0)
    n=abs(n)
    out=sign
    for i,p in enumerate(support,1):
        while n%p==0:
            n//=p
            out ^= 1<<i
    assert square(n), ("unexpected squareclass support",n)
    return out

def representative(z):
    r=-1 if z&1 else 1
    for j,p in enumerate(support,1):
        if z>>j&1:r*=p
    return r

def in_quadratic_square(a,b,d):
    # Square in Q(sqrt(d)); d is a nonsquare but need not be squarefree.
    if not b:
        return square(a) or square(a*d)
    norm=a*a-d*b*b
    if not square(norm):return False
    r=isqrt(norm)
    return square(2*(a+r)) or square(2*(a-r))

def lift(F,H):
    # alpha=(-B+sqrt(delta))/(2A). Test (2A)^6*f(alpha) as an
    # actual square in the residue field, not just its rational norm.
    A,B,C=H
    d=discriminant(H)
    a,b=1,0
    for p,q,r in F:
        s=p*(B*B+d)-2*A*q*B+4*A*A*r
        t=-2*p*B+2*A*q
        a,b=a*s+d*b*t,a*t+b*s
    return in_quadratic_square(a,b,d)

def run(branch,ids,twist):
    F=list(G[i] for i in ids)
    F[0]=tuple(twist*v for v in F[0])
    assert all(not square(discriminant(P)) for P in F)
    assert all(resultant(P,Q) for P,Q in combinations(F,2))
    basis={}; cert=[]; tally=Counter()
    def consider(n,m,witness):
        i,j=squareclass(n),squareclass(m)
        z=i|(j<<5)
        while z:
            k=z.bit_length()-1
            if k not in basis:
                basis[k]=z
                cert.append((witness,representative(i),representative(j)))
                return
            z^=basis[k]

    # The global map is evaluation of (G0,G1) mod squares on degree-zero
    # divisors. Both functions have even divisors after dividing by a
    # squared linear denominator, so the map annihilates 2J(Q).
    # Subtract the hyperelliptic fiber over infinity from degree-2 points.
    # This fiber contributes a square to both evaluations.
    for i,P in enumerate(F):
        v=[resultant(P,Q) for Q in F]
        v[i]=v[(i+1)%3]*v[(i+2)%3]
        consider(v[0],v[1],("branch-pair",i))

    # Compute squareclasses on rational point differences relative to a
    # fixed rational point. Sign of y does not affect the evaluation.
    ref=None
    for u,v in [(1,0)]+[(u,v) for v in range(1,151) for u in range(-150,151) if gcd(u,v)==1]:
        a,b,c=[val(P,u,v) for P in F]
        if not square(a*b*c):continue
        tally["rational x found"]+=1
        if ref is None:ref=(u,v,a,b)
        consider(a*ref[2],b*ref[3],("point difference",(u,v),ref[:2]))
        if len(basis)>=4:break

    # A closed quadratic point yields a rational divisor class, even
    # though its two points need not be individually rational. For an
    # irreducible H of degree 2, the evaluations are Res(H,G_i) up to
    # a rational square. Publish H so every generator can be rebuilt.
    previous=0
    for height in (4,10,20,36,60):
        if len(basis)>=4:break
        for A in range(1,height+1):
            if len(basis)>=4:break
            for B in range(-height,height+1):
                if len(basis)>=4:break
                for C in range(-height,height+1):
                    if max(A,abs(B),abs(C))<=previous or gcd(A,B,C)!=1:continue
                    H=(A,B,C)
                    d=discriminant(H)
                    if square(d):continue
                    n,m,k=(resultant(H,P) for P in F)
                    if not n*m*k or not square(n*m*k):continue
                    tally["square norms"]+=1
                    if not lift(F,H):continue
                    tally["verified quadratic lifts"]+=1
                    consider(n,m,("quadratic divisor",H))
                    if len(basis)>=4:break
        previous=height

    # Rational 2-torsion on a genus-two Jacobian corresponds to rational
    # unordered pairs of its six branch points. Here the only such pairs
    # are the three irreducible quadratic factors, so dim J(Q)[2]=2.
    # Four independent images therefore prove rank >= 2 unconditionally.
    lower=max(0,len(basis)-2)
    print("twist",branch,"factor ids",ids,"model",F,flush=True)
    print("independent divisor evaluations (witness, first class, second class):",cert)
    print("global image dimension >=",len(basis),"rank >=",lower,
          "rank <= 2 from turn 7; exact rank 2:",lower==2,
          "search counts",dict(tally),flush=True)
    assert lower<=2
    return lower

bounds=[run(*case) for case in cases]
print("Pattern",S,"four best quotient rank intervals:",[(n,2) for n in bounds],
      "new five-point exclusions from this computation: 0")
```
