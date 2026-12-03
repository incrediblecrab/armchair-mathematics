```python
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import accumulate, product
from math import comb
from time import monotonic
import numpy as np

n = 15
seed, target = (7, 5, 3), (5, 4, 3, 2, 1)

def partitions(s, cap):
    if not s:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for u in partitions(s-a, a):
            yield (a,) + u

def trim(p):
    return tuple(x for x in p if x)

def stat(p):
    return sum(i*x for i,x in enumerate(p))

def arm(p):
    return sum(comb(x,2) for x in p)

def dominates(p,u):
    return all(sum(p[:i]) >= sum(u[:i]) for i in range(1,len(u)+1))

def inter(p,u):
    v = u + (0,)*max(0,len(p)-len(u))
    return len(u)<=len(p) and all(a>=b>=c for a,b,c in zip(p,v,p[1:]+(0,)))

@cache
def strips(p):
    out = []
    for v in product(*(range(b,a+1) for a,b in zip(p,p[1:]+(0,)))):
        r = sum(p)-sum(v)
        if r:
            cols = {j for a,b in zip(p,v) for j in range(b+1,a+1)}
            phi = tuple(p.count(j) for j in cols if j+1 not in cols)
            assert all(phi)
            out.append((r,trim(v),phi))
    return out

@cache
def psi(p,u):
    assert inter(p,u)
    v = u+(0,)*(len(p)-len(u))
    cols = {j for a,b in zip(p,v) for j in range(b+1,a+1)}
    f = Counter()
    for i,(a,b) in enumerate(zip(p,v)):
        if a==b:
            continue
        for j in range(1,b+1):
            if j not in cols:
                l = sum(s>=j for s in v[i+1:])
                L = sum(s>=j for s in p[i+1:])
                f[b-j,l+1] += 1
                f[b-j+1,l] -= 1
                f[a-j,L+1] -= 1
                f[a-j+1,L] += 1
    return tuple((a,b,e) for (a,b),e in f.items() if e)

sources = tuple(p for p in partitions(n,n) if len(p)==3)
assert len(sources)==19

def extract(mu):
    stride = n+stat(mu)+1
    R = comb(len(mu),2)
    U = (2*len(mu))**n * comb(stat(mu)+R,R) * 2**min(R,stat(mu))
    width = ((2*U+1).bit_length()+7)//8
    w = 8*width
    digits = (1+max(map(arm,sources)))*stride
    L = w*digits
    mask, B = (1<<L)-1, 1<<w
    def times(v,s):
        return (v-(v<<s)) & mask if s<L else v
    def divide(v,s):
        assert s>0
        while s<L:
            v = (v+(v<<s)) & mask
            s *= 2
        return v
    def weighted(v,p,u):
        for a,b,e in psi(p,u):
            s = (a*stride+b)*w
            op = times if e>0 else divide
            for _ in range(abs(e)):
                v = op(v,s)
        return v
    @cache
    def geom(p,ex):
        if not ex:
            assert not p
            return 1
        z,c = 0,ex[-1]
        for r,u,phi in strips(p):
            if r<=c:
                v = geom(u,ex[:-1]+((c-r,) if r<c else ()))
                for m in phi:
                    v = times(v,m*w)
                z += v << ((c-r)*stride*w)
        return divide(z & mask,c*stride*w)
    H,ans = {},{}
    for c in range(n//3+1):
        two = {}
        for b in range((n-c)//2+1):
            a = n-c-b
            ab = trim((a,b))
            ex = tuple(sorted(trim((a,b,c)),reverse=True))
            v = geom(mu,ex)
            for pair,h in two.items():
                if inter(pair,(a,)):
                    v -= weighted(h,pair,(a,))
            two[ab] = v = v & mask
            if b<c:
                continue
            p = trim((a,b,c))
            for prev,h in H.items():
                if (prev[2] if len(prev)==3 else 0)<c and inter(prev,ab):
                    v -= weighted(h,prev,ab)
            H[p] = v = v & mask
            if not c:
                continue
            for i,row in enumerate(p):
                for j in range(1,row+1):
                    leg = sum(s>=j for s in p[i+1:])
                    v = times(v,((row-j+1)*stride+leg)*w)
            raw = v.to_bytes(width*digits,'little')
            A,carry = {},0
            for ix in range(digits):
                s = int.from_bytes(raw[ix*width:(ix+1)*width],'little')+carry
                carry = int(s>=B//2)
                s -= B*carry
                if s:
                    ij = divmod(ix,stride)
                    assert ij[0]<=arm(p) and abs(s)<=U, (p,mu,ij,s)
                    A[ij] = s
            ans[p] = A
    geom.cache_clear()
    assert set(ans)==set(sources)
    return ans

def exact_div(v,r):
    for _ in range(r):
        v = list(accumulate(v))
        assert v and v.pop()==0, "inexact division by (1-t)"
    return v

def boundary_control(p,mu,A):
    if p!=mu and len(mu)!=n:
        return
    if p==mu:
        F = {(0,0):1}
        factors = [(row-j,1+sum(x>=j for x in p[i+1:]))
                   for i,row in enumerate(p) for j in range(1,row+1)]
    else:
        F = {(arm(p),0):1}
        factors = [(0,j) for j in range(1,n+1)]
    for a,b in factors:
        G = Counter(F)
        for (i,j),z in F.items():
            G[i+a,j+b] -= z
        F = {ij:z for ij,z in G.items() if z}
    assert F==A, (p,mu,"boundary formula")

def certify(p,mu,A):
    assert bool(A)==dominates(p,mu), (p,mu,"dominance")
    if not A:
        return [0]*8
    boundary_control(p,mu,A)
    M,N = max(j for i,j in A), max(i for i,j in A)
    I = min(i for i,j in A)
    J = min(j for i,j in A if i==I)
    assert (M,N,A[N,M])==(n+stat(mu),arm(p),(-1)**n)
    # Cancel a verified common power before specialization. This reduces
    # the chamber degree as well as the cost of each exact division.
    g = len(mu)
    r = n-g
    order = max(1,r)
    rows = {}
    for (i,j),z in A.items():
        rows.setdefault(i,[0]*(M+1))[j] = z
    red = [(i-I,[(j,z) for j,z in enumerate(exact_div(row,g)) if z])
           for i,row in rows.items()]
    def quotient(k):
        v = [0]*((N-I)*k+M-g+1)
        for i,row in red:
            offset = i*k
            for j,z in row:
                v[offset+j] += z
        return exact_div(v,r)  # coefficient list shifted down by k*I
    finite = gaps = actual = origin_gaps = pos = neg = 0
    bands,bulk = [],[[] for _ in range(order)]
    for k in range(1,M+order+1):
        v = quotient(k)
        assert len(v)-1==(N-I)*k+stat(mu) and v[-1]==1
        lo = next(i for i,z in enumerate(v) if z)
        negative = min(v)<0
        if negative:
            bad = [(k,k*I+i,z) for i,z in enumerate(v) if z<0]
            print("CANDIDATE ONLY",p,mu,bad[:3],flush=True)
            actual += len(bad)
        if k<=M:
            zeros = v.count(0)
            gaps += zeros-lo
            finite += sum(z>0 for z in v) if negative else len(v)-zeros
        else:
            if k==M+1:
                assert lo==J and v[lo]==A[I,J]
                origin_gaps = v.count(0)-lo
            mat = np.array(v+[0]*((N-I+1)*k-len(v)),dtype=object).reshape(N-I+1,k)
            bands.append(mat[:,:M])
            for x in range(k-M):
                bulk[x].append(mat[:,M+x])
        if (p,mu)==(seed,target) and k in (1,2,3,10):
            mid = (lo+len(v)-1)//2
            print("seed k, support, middle (degree,value):",k,(k*I+lo,k*N+stat(mu)),
                  (k*I+mid,v[mid]),flush=True)
    def tally(x):
        nonlocal pos,neg
        nn = int(np.count_nonzero(x<0))
        pos += int(np.count_nonzero(x))-nn
        neg += nn
    bands = np.stack(bands)
    for _ in range(order):
        tally(bands[0])
        bands = np.diff(bands,axis=0)
    grid = [np.stack(row) for row in bulk]
    for i in range(order):
        y = grid[0]
        for _ in range(order-i):
            tally(y[0])
            y = np.diff(y,axis=0)
        grid = [b-a[:-1] for a,b in zip(grid,grid[1:])]
    # Account also for certified zero differences above the reduced
    # degree, and chambers below q-valuation I, in the order-14 counts.
    zeros = (N+1)*(n*M+n*(n+1)//2)-pos-neg
    if neg:
        for k in range(M+order+1,M+4*n+1):
            bad = [(k,k*I+i,z) for i,z in enumerate(quotient(k)) if z<0]
            if bad:
                print("CANDIDATE ONLY",p,mu,bad[:3],flush=True)
                actual += len(bad)
        print("negative Newton differences",p,mu,neg,flush=True)
    if (p,mu)==(seed,target):
        print("seed (q,t)-degree, terms, negative terms:",(N,M),len(A),sum(x<0 for x in A.values()))
        print("seed lowest q row:",I,sorted((j,z) for (i,j),z in A.items() if i==I))
        print("seed finite+, gaps, Newton+,0,-:",finite,gaps,pos,zeros,neg,flush=True)
    return [1,finite,gaps,pos,zeros,neg,actual,origin_gaps]

ps = [target]+[p for p in partitions(n,n) if p!=target]
assert len(ps)==len(set(ps))==176
start = monotonic()
totals = [0]*8
digest = sha256()
for count,mu in enumerate(ps,1):
    for p,A in sorted(extract(mu).items()):
        result = certify(p,mu,A)
        totals = [x+y for x,y in zip(totals,result)]
        digest.update((repr((p,mu,sorted(A.items())))+"\n").encode("ascii"))
    if count%16==0:
        print("targets",count,"pairs",19*count,"cumulative statistics",totals,
              "seconds",round(monotonic()-start,1),flush=True)
print("FINAL: nonzero, finite positive, finite internal gaps, Newton positive, zero, negative,"
      " actual negative, internal gaps at large-k chamber origins:",totals)
print("dominance zeros",19*176-totals[0],"numerators SHA256",digest.hexdigest())
```
