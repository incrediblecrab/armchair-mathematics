```python
from array import array
from bisect import bisect_right
from collections import Counter, defaultdict
from math import prod
import numpy as np
from scipy.sparse import csr_matrix
from sympy import primerange

# X=r+W is the outermost radius. For m<p<=m+X, put h=m+X-p.
# A selected radius X-s contributes zero modulo p if s>h. Otherwise
# Lucas gives binom(2m,m+X-s) = binom(2m-p,h-s) mod p.
# Thus a prime tests only the prefix of strides <=h, regardless of how
# large the other strides are. Reflection contributes a common factor 2.
def offsets(ds, h):
    a = [0]
    for d in ds:
        a += [s+d for s in a if s+d <= h]
    return a

def extensions(ds, oldh, h, cap):
    yield ds
    if len(ds) == 4:
        return
    w = sum(ds)
    k = max(w, oldh)
    for d in range(k+1+k%2, min(h, cap-w)+1, 2):
        if (w+d) << (3-len(ds)) > cap:
            break
        yield from extensions(ds+(d,), oldh, h, cap)

def experiment(u, wlimit):
    t = 1 << (6*u+2)
    m = t*t//2-1
    R = (234*t-401)//200
    lo = max(20, 5+12*t//200)+1
    hi = min(m, R+wlimit)
    primes = list(primerange(m+1, m+hi+1))
    assert primes[0] <= m+lo
    groups, rows = defaultdict(list), []
    for i, p in enumerate(primes):
        hmax = min(m+hi, primes[i+1]-1 if i+1 < len(primes) else m+hi)-p
        c = [1]
        for j in range(hmax):
            c.append(c[-1]*(2*m-p-j)*pow(j+1,-1,p) % p)
        rows.append(c)
        for h in range(max(0, m+lo-p), hmax+1):
            groups[h].append(i)
    assert sum(map(len,groups.values())) == hi-lo+1
    H = max(groups)
    patterns = sorted(extensions((), -1, H, wlimit), key=lambda ds: ds[-1] if ds else 0)
    largest = [ds[-1] if ds else 0 for ds in patterns]
    indices, signs, indptr = array('i'), array('b'), [0]
    for ds in patterns:
        ss = offsets(ds, H)
        indices.extend(ss)
        signs.extend(1-2*(s%2) for s in ss)
        indptr.append(len(indices))
    mat = csr_matrix((np.frombuffer(signs,dtype=np.int8).astype(np.int64),
                      np.frombuffer(indices,dtype=np.int32), np.array(indptr)),
                     shape=(len(patterns),H+1))
    stats, hits = Counter(), []
    widep = 1000000007
    assert widep > 2*m
    q = [1]
    for x in range(hi):
        q.append(q[-1]*(m-x)*pow(m+x+1,-1,widep) % widep)

    def viable(ds, h, X):
        cap = min(wlimit,X-1)
        w = sum(ds)
        if len(ds) == 4:
            return w <= cap and X-w <= R
        for _ in range(4-len(ds)):
            k = max(w,h)
            w += k+1+k%2
        return w <= cap

    def finish(ds,X):
        stats["complete, checked at large prime"] += 1
        W = sum(ds)
        ss = offsets(ds,W)
        a = [(1-2*(s%2))*q[X-s] for s in ss]
        if any(sum(v*(X-s)**j for v,s in zip(a,ss)) % widep for j in (0,2)):
            return
        stats["exact checks"] += 1
        r = X-W
        def product(l,h):
            if h-l < 64:
                return prod(range(l,h+1))
            k = (l+h)//2
            return product(l,k)*product(k+1,h)
        a = [(1-2*(s%2))*product(m-r-s+1,m-r)*product(m+r+s+1,m+r+W)
             for s in ss]
        deficit = next(j for j in range(0,32,2) if sum(v*(r+s)**j for v,s in zip(a,ss)))
        if deficit >= 4:
            hits.append((2*m,r,ds,deficit))

    def refine(ds, oldh, i, X):
        if len(ds) == 4:
            finish(ds,X)
            return
        cap = min(wlimit,X-1)
        if i < 0:
            for e in extensions(ds,oldh,cap,cap):
                if len(e) == 4 and viable(e,cap,X):
                    finish(e,X)
            return
        p = primes[i]
        h = m+X-p
        c = [1]
        for j in range(h):
            c.append(c[-1]*(2*m-p-j)*pow(j+1,-1,p) % p)
        for e in extensions(ds,oldh,h,cap):
            if not viable(e,h,X):
                continue
            stats["earlier-prime prefix tests"] += 1
            ss = offsets(e,h)
            a = [(1-2*(s%2))*c[h-s] for s in ss]
            if sum(a) % p == 0 and sum(v*(X-s)**2 for v,s in zip(a,ss)) % p == 0:
                refine(e,h,i-1,X)

    for h, ii in groups.items():
        P = np.array([primes[i] for i in ii],dtype=np.int64)
        C = np.zeros((H+1,len(ii)),dtype=np.int64)
        for col,i in enumerate(ii):
            C[:h+1,col] = rows[i][h::-1]
        stop = bisect_right(largest,h)
        batch = max(1,min(2048,500000//len(ii)))
        for b in range(0,stop,batch):
            A = mat[b:min(b+batch,stop)] @ C
            assert 16*int(P.max()) < 2**63
            for row,col in zip(*np.nonzero(A % P == 0)):
                ds = patterns[b+int(row)]
                i = ii[col]
                p = primes[i]
                X = p-m+h
                if not viable(ds,h,X):
                    continue
                stats["first-prime viable zeroth zeros"] += 1
                ss = offsets(ds,h)
                if sum((1-2*(s%2))*rows[i][h-s]*(X-s)**2 for s in ss) % p == 0:
                    stats["first-prime viable double zeros"] += 1
                    refine(ds,h,i-1,X)
    print("u",u,"n",2*m,"W limit",wlimit,"r upper bound",R,
          "outer radii exhaustively screened",(lo,hi),"max primary h",H,
          "stats",dict(stats),"certified (n,r,strides,deficit)",hits,flush=True)

experiment(1,32766)  # all feasible widths at this dimension
experiment(2,65536)  # beyond the width threshold for u>=3
```
