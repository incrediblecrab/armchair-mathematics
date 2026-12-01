```python
from itertools import permutations
from collections import Counter
from fractions import Fraction
from math import comb
from sympy.polys.rings import ring
from sympy import ZZ

R,Q,P = ring("Q,P", ZZ)

def flag_gamma(r,a):
    # A partial flag with prescribed ranks has one pivot permutation
    # increasing inside each rank block. Inversions are free entries in
    # echelon form: over P for two base pivots, over Q otherwise.
    # Flag inclusion-exclusion therefore selects the exact descent set.
    hist = [Counter() for _ in range((r-1)//2+1)]
    for w in permutations(range(r)):
        asc = [i for i in range(r-1) if w[i]<w[i+1]]
        if (r-2 in asc) or any(y==x+1 for x,y in zip(asc,asc[1:])):
            continue
        iq=ip=0
        for i in range(r):
            for j in range(i+1,r):
                if w[i]>w[j]:
                    if w[j]>=a:
                        ip+=1
                    else:
                        iq+=1
        hist[len(asc)][iq,ip]+=1
    return [R.from_dict(dict(h)) for h in hist]

def substitute(f,q,p):
    return sum((c*q**i*p**j for (i,j),c in f.items()),R.zero)

def val(f,q,p):
    return int(sum(c*q**i*p**j for (i,j),c in f.items()))

def positive(f):
    return f.get((0,0),0)>0 and all(c>=0 for c in f.values())

def certify(f):
    # Q=p or Q>=p^2; p=2+v. If necessary partition by small integer p.
    for p0 in (2,3,5,8,16,32):
        p=P+p0
        diag=substitute(f,p,p)
        ext=substitute(f,Q+p*p,p)
        if positive(diag) and positive(ext):
            exceptions=[]
            for n in range(2,p0):
                if val(f,n,n)<=0 or not positive(substitute(f,Q+n*n,R(n))):
                    exceptions.append(n)
            return p0,exceptions
    return None

benchmarks={
 (3,2): (1162261467,762169500,50483520),
 (4,2): (68630377364883,54696402668718,7722520054560)
}
for r,limit in ((5,Fraction(4,9)),(6,Fraction(3,4))):
    for a in range(1,r-1):
        b=r-a
        g=flag_gamma(r,a)
        if (a,b) in benchmarks:
            assert tuple(val(f,9,3) for f in g)==benchmarks[a,b]
        A,B,C=g
        gap=limit.numerator*B**2-4*limit.denominator*A*C
        answer=certify(gap)
        diag=[substitute(f,P,P) for f in g]
        nums,den=4*diag[0]*diag[2],diag[1]**2
        assert nums.degree(1)==den.degree(1)
        asymp=Fraction(int(nums.LC),int(den.LC))
        print("shape",(a,b),"strict physical bound",limit,
              "(p0,unresolved smaller integers)",answer,
              "diagonal asymptotic ratio",asymp)
        if b==2:
            ray=[substitute(f,2*P,P) for f in g]
            nums,den=4*ray[0]*ray[2],ray[1]**2
            assert nums.degree(1)==den.degree(1)
            print("  formal Q=2p ray asymptotic ratio",
                  Fraction(int(nums.LC),int(den.LC)))
            n=3
            q0=9
            print("  signs cross-check, exact Gamma at p=3,Q=9",
                  [val(f,q0,n) for f in g])
```
