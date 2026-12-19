```python
from fractions import Fraction as F
from math import gcd, lcm, prod, isqrt
from collections import Counter
from functools import cache
from sympy import factorint

rows = [
 (0,1,3,4,10,13),
 (0,2,13,18,31,53),(0,2,13,18,41,53),(0,2,13,27,41,53),
 (0,2,13,31,41,53),(0,2,13,18,48,53),(0,1,12,22,51,53),
 (0,1,22,35,40,53),(0,2,13,31,52),(0,2,13,31,46,53),
 (0,2,27,38,41,53),(0,1,12,15,51,53),(0,1,12,17,30,51),
 (0,2,18,27,31,51),(0,5,22,35,40,53),(0,2,27,31,48,53),
 (0,1,12,37,40,52),(0,1,2,31,53,55),(0,1,11,12,23,24),
 (0,2,24,26,53,55),(0,3,22,25,51,54),(0,1,3,13,53,54),
 (0,1,23,41,52,54),(0,1,2,12,53,55),(0,1,11,30,41,52)]
rows[8] = (0,2,13,18,31,52)
assert all(len(S)==len(set(S))==6 for S in rows)

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

def point(S,x):
    return sq(prod(x.numerator + s*x.denominator for s in S))

def centers(S):
    # r=(t_b-t_a)/(t_e-t_a); any admissible primitive triple has span <=56.
    a,b,e = S[0],S[1],S[-1]
    out={}
    for v in range(1,57):
        for u in range(v-56,57):
            if gcd(u,v)!=1 or u in (0,v):
                continue
            k=(e-a)*u
            m=(b-a)*v
            if k==m:
                continue
            c=F(m*e-k*b,k-m)
            if -c in S or not point(S,c):
                continue
            z=[1/(c+s) for s in S]
            ds=[zj-min(z) for zj in z]
            L=lcm(*(x.denominator for x in ds))
            n=[int(L*x) for x in ds]
            D=F(L,gcd(*n))
            E=-D*min(z)
            T=tuple(sorted(D*x+E for x in z))
            assert all(t.denominator==1 for t in T)
            if T[-1]<=56:
                out[c]=(D,E,tuple(map(int,T)))
    return out

@cache
def sf(n):
    return prod(p for p,e in factorint(n).items() if e%2)

def test(T,Z):
    out=[]
    for g0 in range(1,56//max(T)+1):
        for g in (g0,-g0):
            j0=min(0,g*max(T)); j1=max(0,g*max(T))
            for h in range(-j0,57-j1):
                R=g*Z-h
                A,B=R.numerator,R.denominator
                vals=[A+B*(h+g*t) for t in T]
                v=max(vals)
                if v<=0 or not all(sq(v*n) for n in vals):
                    continue
                d=sf(v)
                a,q=d*A,d*B
                hits=tuple(i for i in range(57) if sq(a+q*i))
                assert set(h+g*t for t in T)<=set(hits)
                out.append((len(hits),a,q,hits,h,g))
    return out

H=1024
benchmark=tuple(i for i in range(57) if sq(1+24*i))
print("benchmark",benchmark)
ncent=0
for S in rows:
    C=centers(S)
    if not C:
        continue
    ncent+=len(C)
    X=set(C)|set(map(F,(-s for s in S)))
    # Exact rational-height search, NOT a completeness certificate.
    # A homogeneous modular sieve restricts numerators without omitting points.
    for den in range(1,H+1):
        M=11*13
        ok=[]
        for p in (11,13):
            ok.append({i for i in range(p) if pow(prod(i+s*den for s in S)%p,(p-1)//2,p) in (0,1)})
        for r in range(M):
            if r%11 not in ok[0] or r%13 not in ok[1]:
                continue
            for n in range(-H+((r+H)%M),H+1,M):
                if gcd(n,den)==1 and sq(prod(n+s*den for s in S)):
                    X.add(F(n,den))
    print("S",S,"finite nonbranch x (search + admissible centers)",
          sorted(str(x) for x in X if -x not in S))
    for c,(D,E,T) in sorted(C.items()):
        Z={D/(x-c)-E for x in X if x!=c}|{-E}
        assert all(sq(prod(z.numerator+t*z.denominator for t in T)) for z in Z)
        if S==rows[0] and c==2:
            assert (D,E,T)==(60,-4,(0,1,6,8,16,26))
        scores=[entry for z in Z for entry in test(T,z)]
        print(" c,D,E,T",str(c),str(D),str(E),T,
              "Z count incl old infinities",len(Z),
              "placements",sum(2*(57-g*max(T)) for g in range(1,56//max(T)+1)),
              "six-hit score histogram",dict(sorted(Counter(v[0] for v in scores).items())),
              "best",max(scores,default=None))
print("source shapes",len(rows),"admissible nonbranch centers",ncent)
```
