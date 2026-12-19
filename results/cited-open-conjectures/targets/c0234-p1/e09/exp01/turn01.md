```python
from itertools import combinations
from collections import Counter
from math import comb, prod
from random import Random
from sympy import primerange

def det(M, p=None):
    M = [row[:] for row in M]
    sign, prev = 1, 1
    for j in range(len(M)-1):
        i = next((i for i in range(j,len(M)) if M[i][j]), None)
        if i is None:
            return 0
        if i != j:
            M[i], M[j] = M[j], M[i]
            sign = -sign
        pivot = M[j][j]
        inv = pow(prev,-1,p) if p else None
        for i in range(j+1,len(M)):
            v = M[i][j]
            for k in range(j+1,len(M)):
                a = pivot*M[i][k] - v*M[j][k]
                M[i][k] = a*inv % p if p else a//prev
            M[i][j] = 0
        prev = pivot
    v = sign*M[-1][-1]
    return v % p if p else v

def minor(A,b,d,p=None):
    rows = []
    for i in range(d):
        f = A[::-1] if i%2 else b[::-1]
        rows.append([f[j-i//2] if 0 <= j-i//2 < len(f) else 0 for j in range(d)])
    return det(rows,p)

def peel(A,b,p):
    A,b = A[:],b[:]
    m = len(A)-1
    w = []
    for j in range(2*m,0,-1):
        if not A[-1] or not b[-1]:
            return None
        if j%2 == 0:
            v = A[-1]*pow(b[-1],-1,p)%p
            A = [(a-v*t)%p for a,t in zip(A,[0]+b)][:-1]
        else:
            v = b[-1]*pow(A[-1],-1,p)%p
            b = [(t-v*a)%p for a,t in zip(A,b)][:-1]
        w.append(v)
    assert A == [1] and b == []
    return w[::-1]

def trim(f):
    while f and not f[-1]:
        f.pop()
    return f

def addmul(f,v,g,shift,p):
    r = f[:] + [0]*max(0,len(g)+shift-len(f))
    for j,x in enumerate(g,shift):
        r[j] = (r[j]+v*x)%p
    return trim(r)

def forward(w,p):
    A,b,c,D = [1],[],[],[1]
    for j,v in enumerate(w):
        if j%2 == 0:
            b,D = addmul(b,v,A,0,p),addmul(D,v,c,1,p)
        else:
            A,c = addmul(A,v,b,1,p),addmul(c,v,D,0,p)
    return A,b,c,D

def replay(w,p,k):
    n = len(w)
    left,right = [0]*(k+1),[0]*(k+1)
    seen = [set(),set()]
    for j,v in enumerate(w+[-v for v in w]):
        side = j%2
        a,other = (right,left) if side else (left,right)
        seen[side].add(tuple(a))
        a[0] = (a[0]+v)%p
        for i in range(2,k+1):
            product = right[0]*left[i-2] if i%4 >= 2 else left[0]*right[i-2]
            a[i] = (product-other[i])%p
            if i == 2 and not side:
                a[1] = a[2]
        assert left[1] == left[2] and right[1] == 0
        assert all((left[i]+right[i]-(right[0]*left[i-2] if i%4>=2 else left[0]*right[i-2]))%p == 0
                   for i in range(2,k+1))
    assert not any(left+right) and [len(s) for s in seen] == [n,n]

def H(ts,p):
    return prod(ts)*prod(x-y for x,y in combinations(ts,2))%p

def bpoly(ts,p):
    f = [1]
    for t in ts:
        f = addmul(f,-t,f,1,p)
    return f

def interpolate(ts,us,m,p):
    h = H(ts,p)
    b = bpoly(ts,p)
    HD = [h*v%p for v in b]
    for i,u in enumerate(us):
        others = ts[:i]+ts[i+1:]
        HD = addmul(HD,(-1)**i*u*H(others,p),bpoly(others,p),1,p)
    D = [v*pow(h,-1,p)%p for v in HD]
    D += [0]*(m-len(D))
    assert D[0] == 1
    for t,u in zip(ts,us):
        assert (sum(a*pow(t,m-i,p) for i,a in enumerate(D))-u)%p == 0
    return D+[1],b,D

def bound(m):
    delta = 2*m**3+2*m-2
    q = delta+2
    while (q-delta-1)**2 <= 4*(m-1)**2*q:
        q += 1
    return delta,q

rng = Random(260312)
checks = Counter()
for m in range(2,13):
    dlist = range(1,2*m)
    br = sum((d+1)//2 for d in dlist)
    ar = sum(d//2 for d in dlist)
    assert 2*(m-1)+2*br+2*m*ar == bound(m)[0]
    for d in dlist:
        L = m-1-d//2
        b = [(-1)**j*comb(L,j) if j<=L else 0 for j in range(m)]
        v = minor([0]*m+[1],b,d)
        assert abs(v) == 1
        checks["integral specialized minors"] += 1
for p in (2,3,5,11):
    for m in range(2,7):
        for trial in range(50):
            A = [1]+[rng.randrange(p) for _ in range(m-1)]+[1]
            b = [1]+[rng.randrange(p) for _ in range(m-1)]
            ok = all(minor(A,b,d,p) for d in range(1,2*m))
            w = peel(A,b,p)
            assert ok == (w is not None)
            if ok:
                assert forward(w,p)[:2] == (A,b)
            checks["pivot accepts" if ok else "pivot rejects"] += 1
print("criterion checks",dict(checks),flush=True)

for m in (5,7,8):
    n = 2*m
    delta,cut = bound(m)
    stats, masks, unresolved, sample = Counter(), Counter(), [], None
    for p0 in primerange(5,cut):
        p = int(p0)
        roots = {}
        for u in range(p):
            roots.setdefault(u*(u+1)%p,[]).append(u)
        pool = [(t,roots[pow(t,n,p)]) for t in range(1,p) if pow(t,n,p) in roots]
        if len(pool) < m-1:
            unresolved.append((p,len(pool),"too few rational nodes"))
            continue
        found = False
        for attempt in range(12):
            nodes = pool[:m-1] if attempt == 0 else sorted(rng.sample(pool,m-1))
            ts = [t for t,rr in nodes]
            flips = [i for i,(t,rr) in enumerate(nodes) if len(rr)>1]
            for mask in range(1<<len(flips)):
                us = [rr[0] for t,rr in nodes]
                for bit,i in enumerate(flips):
                    if mask>>bit&1:
                        us[i] = nodes[i][1][1]
                A,b,D = interpolate(ts,us,m,p)
                w = peel(A,b,p)
                if w is None:
                    continue
                assert all(minor(A,b,d,p) for d in range(1,n))
                AA,bb,c,DD = forward(w,p)
                assert AA == A and bb == b and DD == trim(D[:])
                for k in (2*n-5,2*n-4):
                    replay(w,p,k)
                if sample is None:
                    sample = (p,ts,us,w)
                stats["first tuple" if attempt == 0 else "resampled tuple"] += 1
                masks[(attempt,mask)] += 1
                found = True
                break
            if found:
                break
        if not found:
            unresolved.append((p,len(pool),"tested tuples did not peel"))
    print("n,delta,integer cutoff",n,delta,cut,"rational successes",dict(stats),
          "first successful (attempt,mask)",sorted(masks.items()),"unresolved",unresolved,
          "sample (p,t,u,w)",sample,flush=True)
```
