```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, lcm, prod
from random import Random
import numpy as np
import sympy as sp

def local_columns(n, D):
    K = sorted({(x-y) % n for x in D for y in D})
    ks = set(K)
    traces = sorted({tuple(sorted(y for x in D if (y := (x+t) % n) in ks))
                     for t in range(n)} - {()})
    at = {x: [i for i,T in enumerate(traces) if x in T] for x in K}
    rng = Random(n + 256*sum(1 << x for x in D))
    order = K.copy()
    for trial in range(256):
        if trial:
            rng.shuffle(order)
        span = [{0} for _ in traces]
        cols = {}
        for x in order:
            bad = set().union(*(span[i] for i in at[x]))
            q = 1 << len(D)
            start = rng.randrange(1,q) if trial else 1
            v = next(((start+j) % q for j in range(q) if (start+j) % q not in bad), None)
            if v is None:
                break
            cols[x] = v
            for i in at[x]:
                span[i].update([s ^ v for s in span[i]])
        else:
            assert check_traces(n,D,cols) > 0
            return cols
    return None

def check_traces(n,D,cols):
    checks = 0
    for t in range(n):
        X = [cols[y] for x in D if (y := (x+t) % n) in cols]
        sums = [0]
        for v in X:
            sums += [z ^ v for z in sums]
        assert len(set(sums)) == (1 << len(X))
        checks += len(sums)-1
    return checks

# Independently instantiate the bounded-order transfer with exact rational
# vertices. The old modulus need not divide the new modulus.
def small_model(n,D):
    assert D[0] == 0 and D == sorted(set(D))
    d = len(D)
    unit = [sp.zeros(1,d-1)] + [sp.eye(d-1)[i,:] for i in range(d-1)]
    groups = defaultdict(list)
    for T in combinations_with_replacement(range(d),3):
        value = sum(D[i] for i in T)
        row = sum((unit[i] for i in T), sp.zeros(1,d-1))
        groups[value % n].append((value,row))
    eq = []
    for group in groups.values():
        u,U = group[0]
        eq.extend((V-U,(v-u)//n) for v,V in group[1:])
    E = sp.Matrix.vstack(*(a for a,b in eq))
    independent = E.T.rref()[1]
    fixed = [eq[i] for i in independent]
    gaps = [(unit[(i+1)%d]-unit[i], int(i==d-1)) for i in range(d)]
    order = sorted(range(d),key=lambda i:(D[(i+1)%d]-D[i])%n)
    walls = [(gaps[i][0]-gaps[j][0],gaps[j][1]-gaps[i][1])
             for i,j in zip(order,order[1:])]
    best = None
    for choices in combinations(walls,d-1-len(fixed)):
        rows = fixed + list(choices)
        M = sp.Matrix.vstack(*(a for a,b in rows))
        if not M.det():
            continue
        X = M.inv()*sp.Matrix([b for a,b in rows])
        lengths = [(a*X)[0]+b for a,b in gaps]
        seq = [lengths[i] for i in order]
        if seq[0] <= 0 or seq != sorted(seq):
            continue
        q = lcm(*(int(v.q) for v in X))
        model = [0]+[int(q*v) for v in X]
        key = (seq[0],-q)
        if best is None or key > best[0]:
            best = key,q,model
    assert best is not None
    _, q, A = best
    assert q <= {6:81,7:108}[d] and len(set(A)) == d
    for group in groups.values():
        for v,V in group:
            assert (V*sp.Matrix(A[1:]))[0]*n == v*q + (
                (group[0][1]*sp.Matrix(A[1:]))[0]*n - group[0][0]*q)
    F = {}
    for i,x in enumerate(D):
        for j,y in enumerate(D):
            u,v = (x-y)%n,(A[i]-A[j])%q
            assert F.setdefault(u,v) == v
    for t in range(n):
        shifts = {(F[y]-A[i])%q for i,x in enumerate(D) if (y := (x+t)%n) in F}
        assert len(shifts) <= 1
    cols = local_columns(q,A)
    assert cols is not None
    pulled = {x:cols[y] for x,y in F.items()}
    checks = check_traces(n,D,pulled)
    print("verified transfer: n,D,rank,model modulus,model D,|K|,original XOR checks",
          n,D,len(independent),q,A,len(F),checks,flush=True)

for n,D in [(6006,[0,1,3,2000,3003,3004]),
            (6006,[0,1,17,2002,2003,4004,4999]),
            (1009,[0,1,2,200,201,450,451])]:
    small_model(n,D)

@lru_cache(None)
def count_suffices(hist):
    shifts = [j for j in range(7,2,-1) for _ in range(hist[j-3])]
    for k in range(3,max(shifts,default=2)+1):
        pairs = sum(j for j in shifts if j>=k)//2
        upper = 8+pairs
        for ell in range(3,8):
            ways = [comb(j,ell) for j in shifts if j>=ell]
            if comb(ell,2)<=pairs:
                upper += min([comb(7,ell)] +
                             [sum(ways[e:])//(k-1-e) for e in range(k-1)])
        if k*upper-4*(k-1)>128:
            return False
    return True

def parts(n,cap,k=3):
    if n==0:
        yield ()
    elif k:
        for x in range(min(n,cap),0,-1):
            for tail in parts(n-x,x,k-1):
                yield (x,)+tail

ii,jj = np.triu_indices(7,1)
digit = np.array([0,0,0,1,16,256,4096,65536],dtype=np.int64)
def finish(n):
    stats = Counter()
    seen, missed = set(), []
    units = [a for a in range(1,n) if gcd(n,a)==1]
    for g in range(1,n):
        if n%g or (h:=n//g)<3:
            continue
        for f in range(7//h+1):
            for runs in parts(7-f*h,h-1):
                lengths = (h,)*f+runs
                rad = [1]+[g]*max(0,f-1)+[n]*(len(lengths)-max(1,f))
                for base in range(0,prod(rad),8192):
                    ids = np.arange(base,min(base+8192,prod(rad)),dtype=np.int64)
                    s = []
                    for r in rad:
                        s.append((ids%r).astype(np.int16))
                        ids //= r
                    keep = np.ones(len(ids),dtype=bool)
                    for j in range(1,len(s)):
                        if lengths[j]==lengths[j-1]:
                            keep &= s[j]>s[j-1]
                    if not keep.any():
                        continue
                    X = np.column_stack([(v[keep]+j*g)%n
                                         for v,k in zip(s,lengths) for j in range(k)])
                    delta = np.abs(X[:,ii]-X[:,jj])
                    w = n//2+1
                    groups = np.minimum(delta,n-delta)+w*np.arange(len(X))[:,None]
                    cnt = np.bincount(groups.ravel(),minlength=w*len(X)).reshape(-1,w)
                    keep = (cnt[:,0]==0) & (cnt[:,g]==7-len(runs))
                    X,cnt = X[keep],cnt[keep]
                    if n%2==0:
                        cnt[:,-1] *= 2
                    code = 2*digit[cnt].sum(axis=1)
                    if n%2==0:
                        code -= digit[cnt[:,-1]]
                    stats["parameters"] += len(X)
                    for c in np.unique(code):
                        if count_suffices(tuple((int(c)>>(4*i))&15 for i in range(5))):
                            continue
                        rows = X[code==c]
                        stats["past count bound"] += len(rows)
                        for row in rows:
                            D = tuple(sorted(map(int,row)))
                            if D in seen:
                                continue
                            orbit = {tuple(sorted(a*(x-y)%n for x in D))
                                     for y in D for a in units}
                            assert not orbit & seen and n*len(orbit)%7==0
                            seen.update(orbit)
                            cols = local_columns(n,D)
                            if cols is None:
                                missed.append(D)
                            else:
                                stats["certified affine classes"] += 1
                                stats["certified labelled D"] += n*len(orbit)//7
    return stats,missed

total = Counter()
for n in range(101,109):
    stats,missed = finish(n)
    total.update(stats)
    print("tail",n,dict(stats),"unresolved",missed,flush=True)
print("tail totals",dict(total),flush=True)
```
