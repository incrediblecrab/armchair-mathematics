```python
from fractions import Fraction as F
from collections import Counter
import numpy as np

def sign(x):
    return int(x > 0) - int(x < 0)

def qsign(a, b, q):  # sign of a+b*sqrt(q)
    if a*b >= 0:
        return sign(a) or sign(b)
    return sign(a)*sign(a*a-q*b*b)

def layers(M):
    n = len(M)
    L, seen = [[0]], {0}
    while True:
        new = sorted({j for h in L[-1] for j in range(n) if M[h,j]} - seen)
        if not new:
            break
        L.append(new)
        seen.update(new)
    if len(seen) != n:
        return L, "disconnected", None
    for i, block in enumerate(L):
        for j, target in enumerate(L):
            counts = [sum(M[h,l] for l in target) for h in block]
            for a in range(1,len(block)):
                if counts[a] != counts[0]:
                    return L, "irregular", (i,j,block[0],block[a],counts[0],counts[a])
    return L, "regular", None

def test(q,r):
    n = 2*r+2
    br = lambda j: (q**j-1)//(q-1)
    k = br(r+1)
    c = [br((h+1)//2) for h in range(n)]
    b = [k-a for a in c]
    T = np.zeros((n,n),dtype=object)
    for h in range(n-1):
        T[h,h+1], T[h+1,h] = b[h], c[h+1]
    # At x=q^floor(j/2)*[r+1-j]*sqrt(q)^(j mod 2), store the
    # coefficient of sqrt(q)^((j mod 2)*(h mod 2)) in v_h(x).
    vals = []
    for j in range(r+1):
        e, z = j%2, q**(j//2)*br(r+1-j)
        V = [F(1), F(z)]
        for h in range(1,n-1):
            V.append((z*q**(e*(h%2))*V[h]-b[h-1]*V[h-1])/c[h+1])
        assert z*q**e*V[-1] == b[-2]*V[-2]
        vals.append(V)
    # The terminal recurrence certifies the positive roots; parity gives
    # their negatives, accounting for all n distinct parent eigenvalues.
    assert len({vals[j][1]**2*q**(j%2) for j in range(r+1)}) == r+1
    prev,M = np.eye(n,dtype=object),T
    for s in range(1,n):
        if s%2:
            L,status,wit = layers(M)
            if status != "regular":
                yield s//2, status, len(L)-1, wit, L, None
            else:
                d = len(L)-1
                sq = [V[s]**2*q**(j%2) for j,V in enumerate(vals)]
                assert sq[0] == sum(M[0])**2 and max(sq[1:]) < sq[0]
                j = max(range(1,r+1),key=sq.__getitem__)
                flip = 1 if vals[j][s]>=0 else -1
                U = []
                for i,block in enumerate(L):
                    assert all(h%2 == i%2 for h in block)
                    coeff = flip**(i%2)*sum(vals[j][h] for h in block)/sum(vals[0][h] for h in block)
                    U.append((0,coeff) if j%2 and i%2 else (coeff,0))
                def cmp(i,l):
                    a = i*i*(1-U[l][0])-l*l*(1-U[i][0])
                    bcoef = l*l*U[i][1]-i*i*U[l][1]
                    return qsign(a,bcoef,q)
                candidates = range(d//2+1,d+1)
                best = d
                for i in candidates:
                    if cmp(i,best)>0:
                        best=i
                winners = tuple(i for i in candidates if cmp(i,best)==0)
                yield s//2,status,d,winners,L,(j,flip,U)
        if s+1<n:
            TM = np.zeros_like(M)
            for h in range(n):
                if h: TM[h] += c[h]*M[h-1]
                if h+1<n: TM[h] += b[h]*M[h+1]
            N = TM-b[s-1]*prev
            assert np.all(N % c[s+1] == 0)
            prev,M = M,N//c[s+1]
            assert np.all(M>=0)

stats, passing, wins = Counter(), Counter(), Counter()
qs = [2,3,4,5,7,8,9,11,16,25]
for q in qs:
    for r in range(1,13):
        for t,status,d,out,L,data in test(q,r):
            stats[status]+=1
            if status=="regular":
                passing[r,t]+=1
                wins["incidence" if t==0 else "replacement", tuple(d-i for i in out)]+=1
                if not any(i in (d-1,d) for i in out):
                    print("COUNTEREXAMPLE",q,r,t,d,out,L,data,flush=True)
            if q==2 and r in (1,2,4):
                print("sample",q,r,t,status,L,out, "spectral (j,flip,u)" if data else "",data)
print("q",qs,"r=1..12","status",stats)
print("passing (r,t):number of q",sorted(passing.items()))
print("maximizers as offsets from d",wins)
```
