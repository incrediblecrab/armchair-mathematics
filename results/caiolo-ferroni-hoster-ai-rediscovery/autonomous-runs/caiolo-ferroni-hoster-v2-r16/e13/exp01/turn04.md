```python
from math import comb, frexp
from fractions import Fraction
from collections import Counter
import numpy as np

# Test the same truncations for every prime power q and every feasible m
# in ranks 5..14. Use polynomial dependence on q once [2] >= R.
C = 14
Q = C-1

def add(p,v,n):
    if n:
        for i,x in enumerate(v):
            p[i] += n*x

def jump(f,d,aug):
    e = d-1+aug
    p = [0]*(len(f)+e//2)
    for i in range(e//2+1):
        for j,x in enumerate(f):
            p[i+j] += (-1)**(d+1+i)*comb(e-i,i)*x
    return p

FB = [[1]]
B = {}
for r in range(1,C+1):
    p = [0]*(r//2+1)
    for s in range(r):
        for aug in (0,1):
            B[r,s,aug] = jump(FB[s],r-s,aug)
        add(p,B[r,s,1],comb(r,s))
    FB.append(p)

def project(p,rows):
    return [sum(x*y for x,y in zip(p,row)) for row in rows]

def separators(p):
    d = len(p)-1
    z = sorted(abs(x.real) for x in np.roots(p[::-1]))
    for bits in (5,10,20,40):
        points = []
        for j in range(1,d):
            v = (z[j-1]*z[j])**0.5
            den = 1 << max(0,bits-frexp(v)[1])
            points.append(Fraction(-round(v*den),den))
        assert all(t<0 for t in points)
        if points != sorted(set(points),reverse=True):
            continue
        rows = [[1]+[0]*d]
        for j,t in enumerate(points,1):
            rows.append([(-1)**j*t.numerator**i*t.denominator**(d-i) for i in range(d+1)])
        rows.append([0]*d+[1])
        if min(project(p,rows)) > 0:
            return rows,points
    raise ArithmeticError(p)

rows, points, ev = {},{},{}
for R in range(5,C+1):
    rows[R],points[R] = separators(FB[R-1])
    for s in range(R):
        ev[R,s] = project(B[R,s,0],rows[R])

def witnesses(q):
    n = [(q**a-1)//(q-1) for a in range(C)]
    ga,span = [],[]
    for b in range(C):
        ga.append([1] if b==0 else
                  [1]+[ga[b-1][a-1]+q**a*ga[b-1][a] for a in range(1,b)]+[1])
        span.append([comb(n[b],s)-sum(ga[b][a]*span[a][s] for a in range(b))
                     for s in range(C)])
    for k in range(1,C-2):
        def independent(a,s):
            return s-a<k or s==n[a]==a+k
        F = {}
        for b in range(2,C-k):
            r = b+k
            if n[b]<=r:
                continue
            p = [0]*(r//2+1)
            for s in range(r):
                nb = sum(ga[b][a]*span[a][s] for a in range(min(b,s)+1)
                         if independent(a,s))
                add(p,B[r,s,1],nb)
            for a,f in F.items():
                add(p,jump(f,b-a,1),ga[b][a])
            F[b] = p
        for R in range(max(5,k+3),C+1):
            if R-next(a for a,s in enumerate(n) if s>=R)<=k:
                continue
            M = R-k
            # At q >= Q, M is the first feasible m and [2] >= R.
            # c_a is the oriented evaluation vector of the coefficient of
            # [m choose a]_q. Beyond M require c_a >= 0; below M require
            # tails at M >= 0, strictly positive for the complete sum.
            tail = [0]*len(rows[R])
            for a in reversed(range(R)):
                c = [0]*len(tail)
                for s in range(a,R):
                    if independent(a,s):
                        add(c,ev[R,s],span[a][s])
                if a in F and a+k<R:
                    add(c,project(jump(F[a],R-a-k,0),rows[R]),1)
                if a<=M:
                    add(tail,c,ga[M][a])
                yield (R,k,a), (tail.copy() if a<=M else c)

def run():
    small = Counter()
    for q in range(2,Q):
        for (r,k,a),v in witnesses(q):
            if min(v)<0 or (a==0 and min(v)==0):
                print("FINITE SEPARATOR INCONCLUSIVE",q,r,k,a,v)
                return
            small[q] += int(a==0)
    # span(a,s) has degree <= s(a-1) for a>=1. Gaussian multiplicities
    # have degree a(b-a), so induction gives deg(F_b) <= (b+k-1)(b-1).
    # In particular the following bounds apply to each witness component.
    data = {}
    for h in range((C-1)*(C-2)+2):
        for key,v in witnesses(Q+h):
            r,k,a = key
            L = (r-1)*(max(r-k,a)-1)
            if h<=L+1:
                if h==0:
                    data[key] = [[] for _ in v]
                for col,x in zip(data[key],v,strict=True):
                    col.append(x)
    stats = Counter()
    first_bad = []
    for (r,k,a),cols in data.items():
        L = (r-1)*(max(r-k,a)-1)
        for j,seq in enumerate(cols):
            assert len(seq)==L+2
            if a==0:
                assert seq[0]>0
            i = 0
            while len(seq)>1:
                if seq[0]<0 and len(first_bad)<8:
                    first_bad.append((r,k,a,j,i,seq[0]))
                stats["difference_coefficients"] += 1
                seq = [y-x for x,y in zip(seq,seq[1:])]
                i += 1
            assert seq==[0], (r,k,a,j,"degree bound")
            stats["witness_polynomials"] += 1
        stats["(k,R)_all_q_tails"] += int(a==0)
    print("q < Q: numbers of certified nonuniform (k,R) tails",dict(small))
    print("q >= Q:",Q,"rank cap",C,dict(stats),"negative Newton coefficients",first_bad)
    print("signed evaluation points at rank 5 and rank",C,points[5],points[C])

run()
```
