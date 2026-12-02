```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from fractions import Fraction
from math import comb, prod
from collections import Counter
from time import monotonic
import numpy as np
import sympy as sp

# Widen the search across the Ingleton boundary. Split off the four private
# ranks a_i = r-p([4]\i). The remaining tight table q has every triple full.
I = range(4)
edges = list(combinations(I, 2))
perms = list(permutations(I))
def masks(indices):
    return tuple(sum(1 << v for j,v in enumerate(indices) if s >> j & 1)
                 for s in range(1 << len(indices)))
pm = {pi:masks(pi) for pi in perms}

@lru_cache(None)
def distributions(n, k):
    if k == 1:
        return [(n,)]
    return [(i,)+u for i in range(n+1) for u in distributions(n-i,k-1)]

def tight(h):
    for d in combinations_with_replacement(range(h+1), 4):
        stabilizer = [pi for pi in perms if tuple(d[i] for i in pi)==d]
        ub = {e:min(h,d[e[0]]+d[e[1]]) for e in edges}
        ranges = []
        for i,j in edges:
            lo = max(d[i],d[j],
                     *(h+d[v]-ub[tuple(sorted((v,w)))]
                       for v in (i,j) for w in I if w not in (i,j)))
            ranges.append(range(lo,ub[i,j]+1))
        if not all(ranges):
            continue
        p = [h]*16
        p[0] = 0
        for i in I:
            p[1<<i] = d[i]
        # I(i;j|k)>=0 is the only remaining condition beyond the pair bounds.
        previous = [[(n,next(iter(set(e)&set(f)))) for n,f in enumerate(edges[:j])
                     if set(e)&set(f)] for j,e in enumerate(edges)]
        def fill(vals):
            j = len(vals)
            if j == 6:
                q = tuple(p)
                aut = []
                for pi in stabilizer:
                    image = tuple(q[k] for k in pm[pi])
                    if image < q:
                        return
                    if image == q:
                        aut.append(pi)
                yield q,aut
                return
            i,k = edges[j]
            lower = max([ranges[j].start]+[h+d[v]-vals[n] for n,v in previous[j]])
            for b in range(lower,ranges[j].stop):
                p[(1<<i)|(1<<k)] = b
                yield from fill(vals+(b,))
        yield from fill(())

def tables(r):
    for h in range(r+1):
        for q,aut in tight(h):
            for a in distributions(r-h,4):
                if any(tuple(a[i] for i in pi)<a for pi in aut):
                    continue
                yield tuple(q[s]+sum(a[i] for i in I if s>>i&1) for s in range(16))

def violated(p):
    def mi(i,j,s):
        return p[s|i]+p[s|j]-p[s]-p[s|i|j]
    for i,j in combinations((1,2,4,8),2):
        k,l = sorted({1,2,4,8}-{i,j})
        if mi(i,j,0)>mi(i,j,k)+mi(i,j,l)+mi(k,l,0):
            return True
    return False

@lru_cache(None)
def layout(m):
    return [(T,A,C,masks(A),masks(C),
             tuple((C+A).index(i) for i in range(m)))
            for T in range((1<<m)-1)
            for A in [tuple(i for i in range(m) if T>>i&1)]
            for C in [tuple(i for i in range(m) if not T>>i&1)]]

@lru_cache(maxsize=6000)
def groups(rc, shape):
    m = len(shape)
    upper = [rc[1<<i] for i in range(m)]
    if not all(upper):
        return ()
    bysize = {}
    coord = np.indices(tuple(upper),dtype=np.int16)
    ok = np.ones(upper,dtype=bool)
    for s in range(1,1<<m):
        if s.bit_count() > 1:
            ok &= sum(coord[i] for i in range(m) if s>>i&1) < rc[s]
    pos = np.where(ok)
    ix = np.ravel_multi_index(pos,shape)
    size = sum(pos)
    return tuple((int(j),ix[size==j]) for j in np.unique(size))

def engine(r):
    D = (r-1)//2
    bits = 3+4*r+r*(8*r).bit_length()
    B = 1<<bits
    L = [1,1]
    for _ in range(2,r+1):
        L.append(L[-1]-B*L[-2])
    def build(q, ell, top):
        m = len(q).bit_length()-1
        d = tuple(q[1<<i] for i in range(m))
        a = np.zeros(d,dtype=object)
        if not m and not ell:
            a[...] = 1
        for k in range(ell):
            h = ell-k
            a += ((1 if h%2 else -1)*comb(ell,k)*L[h])*lower(q,k)
        for T,A,C,am,cm,perm in layout(m):
            dc = tuple(d[i] for i in C)
            rc = tuple(q[T|c]-q[T] for c in cm)
            g = groups(rc,dc)
            if not g:
                continue
            da = tuple(d[i] for i in A)
            qa = tuple(q[c] for c in am)
            buf = np.zeros((prod(dc),prod(da)),dtype=object)
            for j,idx in g:
                value = np.zeros(da,dtype=object)
                for k in range(ell+1):
                    h = q[-1]+ell-q[T]-j-k
                    assert h>0
                    factor = (1 if h%2 else -1)*comb(ell,k)*L[h-int(top)]
                    value += factor*lower(qa,j+k)
                buf[idx,:] = value.reshape(1,-1)
            a += buf.reshape(dc+da).transpose(perm)
        return a
    @lru_cache(maxsize=6000)
    def lower(q,ell):
        return build(q,ell,False)
    def run(p):
        active = tuple(sorted((i for i in I if p[1<<i]),key=lambda i:p[1<<i]))
        q = tuple(p[c] for c in masks(active))
        a = build(q,0,True)
        d = a.shape
        for i,t in enumerate(d):
            u = a.swapaxes(0,i)
            v = u.copy()
            for s in range(t):
                for j in range(s+1,t):
                    v[s] += comb(t,j-s)*u[j]
            a = v.swapaxes(0,i)
        y = a.ravel()
        idx = np.flatnonzero(y!=0)
        y = y[idx]
        W = np.empty((len(idx),D+1),dtype=object)
        for j in range(D+1):
            nxt = (y+(B>>1))>>bits
            W[:,j] = y-(nxt<<bits)
            y = nxt
        assert idx[0]==0 and not np.any(y)
        return d,idx,W,active
    return run

def sep(W,ts):
    if min(W[:,0])<0 or min(W[:,-1])<0 or min(W[0,0],W[0,-1])<=0:
        return False
    for j,t in enumerate(ts,1):
        n,b = -t.numerator,t.denominator
        y = W[:,-1].copy()
        power = 1
        for col in reversed(range(W.shape[1]-1)):
            power *= b
            y = n*y+power*W[:,col]
        if j%2:
            y = -y
        if min(y)<0 or y[0]<=0:
            return False
    return True

def expand(g,r):
    return tuple(sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)
                     if j<=i<=r-1-j) for i in range(r))

def sturm(H):
    x=sp.Symbol("x")
    f=sp.Poly.from_list(H[::-1],x,domain=sp.QQ).sqf_part()
    seq=f.sturm()
    def V(vals):
        a=[sp.sign(v) for v in vals if v]
        return sum(x!=y for x,y in zip(a,a[1:]))
    return (f.degree(),V(q.LC()*(-1)**q.degree() for q in seq),
            V(q.eval(0) for q in seq),V(q.LC() for q in seq),f.eval(0)==0)

V=(0,2,2,3,2,3,3,4,2,3,3,4,4,4,4,4)
assert tuple(engine(4)(V)[2][0])==(30,150)
start=monotonic()
for r,points in [(5,["1/4"]),(6,["1/8"]),(7,["1/16","1"]),(8,["1/32","1/3"])]:
    ts=tuple(map(Fraction,points))
    run=engine(r)
    count=bad=viol=nz=0
    byactive=Counter()
    complete=True
    for p in tables(r):
        if monotonic()-start>235:
            complete=False
            break
        d,idx,W,active=run(p)
        count+=1
        viol+=violated(p)
        nz+=len(idx)
        byactive[len(d)]+=1
        if not sep(W,ts):
            bad+=1
            if bad<=2:
                print("Shared separator miss (not a counterexample)",r,p,flush=True)
                for e in product((0,5,50),repeat=len(d)):
                    c=np.ones(len(idx),dtype=object)
                    for t,b,j in zip(d,e,np.unravel_index(idx,d)):
                        c*=np.array([comb(b,s) if s<=b else 0 for s in range(t)],
                                    dtype=object)[j]
                    g=tuple(map(int,c@W))
                    H=expand(g,r)
                    info=sturm(H)
                    if info[1]-info[2]+int(info[4])<info[0]:
                        print("Candidate for independent kernel rebuild:",p,
                              active,tuple(a+b for a,b in zip(d,e)),H,info,flush=True)
        if count==1:
            assert all(p[a]<=p[a|b] and p[a]+p[b]>=p[a&b]+p[a|b]
                       for a in range(16) for b in range(16))
    print("rank",r,"complete",complete,"tables up to S4",count,
          "by active class count",sorted(byactive.items()),"Ingleton violating",viol,
          "nonzero weights",nz,"common separators z=-t",points,"misses",bad,
          "elapsed",round(monotonic()-start,1),flush=True)
    if complete:
        assert viol=={5:5,6:26,7:99,8:344}[r]
    if not complete:
        break
```
