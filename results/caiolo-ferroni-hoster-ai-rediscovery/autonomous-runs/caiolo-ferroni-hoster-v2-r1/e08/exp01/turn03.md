```python
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np

# Extend the same test to arbitrary odd prime powers for four level sets,
# up to affine transformations of the output: {0}, squares, squares with
# zero, and all nonzero values. All six nontrivial unions of square classes
# are covered, since multiplying f by a nonsquare exchanges the two signs.
N = 9
sets = ((0,), (1,), (0,1), (1,-1))
T = [[(k,e,c) for k in range(n+1) for e in ((1,-1) if k else (1,))
      for c in ([0,1,-1,None] if k<n else [0,1,-1])] for n in range(N+1)]
idx = [{v:i for i,v in enumerate(row)} for row in T]
accept = np.array([[int(c in S) for S in sets] for _,_,c in T[0]],dtype=object)

def differences(x):
    first = []
    while x:
        first.append(x[0])
        x = [b-a for a,b in zip(x,x[1:])]
    return first

def tables(q):
    eta = 1 if q%4==1 else -1
    @lru_cache(None)
    def norm(k,e,A):
        if k==0:
            return int(A==0)
        if k%2:
            return q**(k-1)+eta**(k//2)*e*A*q**(k//2)
        return q**(k-1)+eta**(k//2)*e*q**(k//2-1)*(q-1 if A==0 else -1)
    M = {(0,0):np.eye(3,dtype=object)}
    edges = [[]]
    for n in range(1,N+1):
        D = np.zeros((len(T[n]),len(T[n-1])),dtype=object)
        for i,(k,e,c) in enumerate(T[n]):
            raw = Counter()
            s = n-k
            if s and c is not None:
                raw[k,e,c] += q**(k+1)*(q**s-1)
            if s and c is None:
                if s>=2:
                    raw[k,e,None] += q**(k+1)*(q**s-q)
                for C in (0,1,-1):
                    raw[k,e,C] += (q-1)*q**k*(1 if C==0 else (q-1)//2)
            if k:
                for A in (1,-1):
                    v = (q-1)//2*norm(k,e,A)
                    if c is None:
                        offsets = {None:q}
                    elif c==0:
                        offsets = {0:1,A:q-1}
                    else:
                        h = 1+eta*A*c
                        offsets = {0:h,1:(q-h-A)//2,-1:(q-h+A)//2}
                    for C,b in offsets.items():
                        raw[k-1,e*A,C] += v*b
                iso = norm(k,e,0)-1
                if iso:
                    raw[k-2,e*eta,c] += iso
                    raw[k-2,e*eta,None] += (q-1)*iso
            for v,w in raw.items():
                if w:
                    assert w>0 and w%(q-1)==0
                    D[i,idx[n-1][v]] = w//(q-1)
            assert sum(D[i]) == q*(q**n-1)//(q-1)
        M[n,n-1] = D
        edges.append([list(map(int,np.flatnonzero(row))) for row in D])
        for b in range(n-2,-1,-1):
            v = D @ M[n-1,b]
            divisor = (q**(n-b)-1)//(q-1)
            assert not np.any(v%divisor)
            M[n,b] = v//divisor
    return M,edges

def evaluate(q,guards=False):
    M,edges = tables(q)
    F,pts,out,guard = [],[],{},{}
    for n in range(N+1):
        p = M[n,0] @ accept
        pts.append(p)
        sp = np.array(p>0,dtype=bool)
        if n:
            for i,js in enumerate(edges[n]):
                for j in js:
                    gap = p[i]-pts[n-1][j]
                    assert min(gap)>=0
                    sp[i] &= gap>0
                    if guards:
                        guard[n,i,j] = (M[n,n-1][i,j],*gap)
        m,r = len(T[n]),n+1
        # Propositions 4.6 and 4.7: include the empty flat first.
        sign = (-1)**r
        f = np.full((m,len(sets),r+1),-sign,dtype=object)
        h = np.zeros_like(f)
        h[:,:,r] = sign
        for b in range(n):
            gap = n-b
            s = (-1)**gap
            v = (M[n,b] @ F[b].reshape(len(T[b]),-1)).reshape(m,len(sets),b+2)
            for a in range(gap+1):
                f[:,:,a:a+b+2] -= s*v
            h[:,:,gap:gap+b+2] += s*v
        h += f
        f[~sp] = 0
        F.append(f)
        if n<4:
            continue
        for i,u in enumerate(T[n]):
            for si,S in enumerate(sets):
                if not sp[i,si]:
                    continue
                a = list(h[i,si])
                assert a[-1]==0 and a[:-1]==a[-2::-1]
                g = []
                for j in range(1+n//2):
                    g.append(a[j]-sum(v*comb(n-2*l,j-l) for l,v in enumerate(g)))
                assert min(g)>0
                out[n,u,si] = tuple(g)
    return out,guard

def subdiscs(g):
    # Positive leading principal minors of the Newton-sum Hermite matrix
    # certify distinct real roots. Return the homogeneous subdiscriminants
    # (degree 2(j-1) in g for the order-j minor).
    d = len(g)-1
    a = g[-1]
    c = [1]+[g[d-i]*a**(i-1) for i in range(1,d+1)]
    p = [d]
    for j in range(1,2*d-1):
        p.append(-(sum(c[k]*p[j-k] for k in range(1,min(j,d+1)))
                   +(j*c[j] if j<=d else 0)))
    B = [[p[i+j] for j in range(d)] for i in range(d)]
    prev = 1
    ans = []
    for k in range(d):
        pivot = B[k][k]
        if k:
            den = a**(k*(k-1))
            assert pivot%den==0
            ans.append(pivot//den)
        if k+1==d:
            break
        if not pivot:
            raise ArithmeticError(("zero Hermite pivot",g,k))
        for i in range(k+1,d):
            for j in range(k+1,d):
                v = pivot*B[i][j]-B[i][k]*B[k][j]
                assert v%prev==0
                B[i][j] = v//prev
        prev = pivot
    return ans

def extend(vals,length):
    v = differences(vals)
    ans = []
    for j in range(length):
        ans.append(v[0])
        for i in range(len(v)-1):
            v[i] += v[i+1]
    return ans

def sweep(q0,small):
    for q in small:
        data,_ = evaluate(q)
        for key,g in data.items():
            assert min(subdiscs(g))>0,(q,key,g)
        print("finite prime power",q,"spanning type/level cases",len(data),flush=True)

    # Every inclusion number is a rational function of q by the hyperplane
    # recursion. It is polynomial: on infinitely many prime powers of this
    # class its values are integers; polynomial division over Q leaves a
    # remainder tending to 0, while the polynomial part has bounded denominator.
    # Hyperplane counts and point-count gaps have degree <= n by growth.
    # Each flag count is <= the number of saturated affine flags, hence has
    # degree <= n(n+1)/2 once the zero/positive span guards are certified.
    D = N*(N+1)//2
    data,guards = [],[]
    for l in range(D+3):
        v,w = evaluate(q0+4*l,l<=N)
        if data:
            assert v.keys()==data[0].keys(),("changing span",q0,l)
        data.append(v)
        if l<=N:
            guards.append(w)
    assert all(w.keys()==guards[0].keys() for w in guards)
    for key in guards[0]:
        for col in zip(*(w[key] for w in guards)):
            ds = differences(list(col))
            assert all(x==0 for x in ds[key[0]+1:])
            assert not any(ds) or (ds[0]>0 and min(ds)>=0),(q0,key,ds)
    # An absent hyperplane transition is zero at N+1 nodes, hence identically zero.
    print("q0",q0,"stable hyperplane edges",len(guards[0]),flush=True)

    rows = {n:{} for n in range(4,N+1)}
    for key in data[0]:
        n,u,s = key
        dest = rows[n]
        sig = tuple(v[key] for v in data)
        dest.setdefault(sig,[]).append((u,s))
    for n in rows:
        L = n*(n+1)//2
        d = n//2
        highest = 2*(d-1)*L
        min_shift = 0
        min_ratio = None
        for seq,labels in rows[n].items():
            cols = []
            for v in zip(*seq):
                co = differences(list(v))
                assert not any(co[L+1:]),(q0,n,labels,"degree")
                assert co[0]>0 and min(co)>=0,(q0,n,labels,"gamma positivity")
                cols.append(extend(list(v[:L+1]),highest+1))
            sub = [subdiscs(g) for g in zip(*cols)]
            for j,v in enumerate(zip(*sub),2):
                U = 2*(j-1)*L
                ds = differences(list(v[:U+1]))
                if min(ds)<0:
                    # Shift the Newton expansion. Check each skipped integer
                    # separately, so a later positive expansion still covers all.
                    shift = 0
                    while min(ds)<0 and shift<100:
                        assert ds[0]>0,("potential failure",q0+4*shift,n,labels,j)
                        for i in range(len(ds)-1):
                            ds[i] += ds[i+1]
                        shift += 1
                    assert min(ds)>=0,(q0,n,labels,j,"not certified")
                    min_shift = max(min_shift,shift)
                assert ds[0]>0
        print("q0",q0,"rank",n+1,"spanning pairs",sum(map(len,rows[n].values())),
              "distinct polynomial G rows",len(rows[n]),
              "maximum Newton certificate shift",min_shift,flush=True)
    print("SYMBOLIC CLASS COMPLETE",q0,flush=True)

sweep(17,[5,9,13])
sweep(19,[3,7,11])
```
