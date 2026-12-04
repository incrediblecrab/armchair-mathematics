```python
from math import comb
from collections import Counter
import numpy as np
from sympy import primerange
from importlib.util import find_spec
from shutil import which

print("lattice tools:", [(m, bool(find_spec(m))) for m in ("fpylll", "flint", "cypari2")],
      [(m, bool(which(m))) for m in ("fplll", "gp", "g++")], flush=True)

def columns(n, p, a):
    d = max(n-3, a*p)
    r = d-a*p
    b = [(-1)**(r-i)*comb(r,i) % p for i in range(r+1)]
    out = {}
    for j in range(a+1):
        c = (-1)**(a-j)*comb(a,j)
        for i in range(n-a*p+1):
            v = tuple(c*b[i-t] % p if t <= n-d and 0 <= i-t <= r else 0
                      for t in range(4))
            if any(v):
                out[j*p+i] = v
    return out

def sums(A, p):
    z = np.zeros((1 << len(A), 4), dtype=np.int64)
    for i,c in enumerate(A):
        z[1<<i:2<<i] = (z[:1<<i]+c) % p
    return z

def keys(x,p):
    return ((x[:,0]*p+x[:,1])*p+x[:,2])*p+x[:,3]

def solutions(cols,p,cap):
    # All pairs for a homogeneous join, or None if the output exceeds cap.
    ks = sorted(cols)
    g = len(ks)//2
    y = keys(sums([cols[k] for k in ks[g:]],p),p)
    order = np.argsort(y)
    sk = y[order]
    del y
    start = min(g,15)
    small = sums([cols[k] for k in ks[:start]],p)
    high = sums([cols[k] for k in ks[start:g]],p)
    out = []
    for h,v in enumerate(high):
        w = keys((-small-v)%p,p)
        lo = sk.searchsorted(w)
        count = sk.searchsorted(w,side="right")-lo
        if len(out)+int(count.sum()) > cap:
            return None
        i = np.repeat(np.arange(len(lo)),count)
        j = order[lo[i]+np.arange(len(i))-np.repeat(np.cumsum(count)-count,count)]
        out.extend((int(l)+(h<<start)) | (int(r)<<g) for l,r in zip(i,j))
    assert 0 in out
    return ks,out

def rank2(rows):
    basis = {}
    for x in rows:
        while x:
            k = x.bit_length()-1
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)

for n in range(8256,8262):
    # The unique 4127/4129 join in turn 3 contains the all-zero assignment.
    # The subsequent center joins fix every layer down to 4091 at zero.
    zero = set(range(n-8147+1)) | set(range(8147,n+1)) | set(range(4091,n-4091+1))
    primes = [(p,a) for a in (1,2) for p in reversed(list(primerange(6400//a,n//a+1)))]
    done = set()
    log = []
    while True:
        progress = False
        for p,a in primes:
            if (p,a) in done: continue
            h = n-a*p
            fresh = {j*p+i for j in range(a+1) for i in range(h+1)
                     if j*p+i not in zero}
            if len(fresh)>40: continue
            if not fresh:
                done.add((p,a))
                continue
            v = columns(n,p,a)
            part = {k:v[k] for k in fresh if k in v}
            ans = solutions(part,p,4096)
            if ans is None: continue
            ks, patterns = ans
            union = 0
            for z in patterns: union |= z
            forced = {k for i,k in enumerate(ks) if not ((union>>i)&1)}
            if len(patterns)==1: done.add((p,a))
            if forced:
                zero.update(forced)
                log.append((p,a,len(part),len(patterns),len(forced)))
                progress = True
        if not progress: break
    w = next(k for k in range(n//2) if k not in zero or n-k not in zero)
    c = 1+max(k for k in range(n//2+1) if k not in zero or n-k not in zero)
    print(n,"new prime joins (p,a,free,survivors,forced)",log,
          "zero ends width",w,"zero center",[c,n-c],flush=True)

    # Project the two dyadic tests exactly with those zero layers, leaving
    # their entire affine GF(2) solution space instead of capping an enumeration.
    s = n-8195
    quarter_vars = set()
    for m in (4,8):
        D = [dict() for _ in range(4)]
        b = [(-1)**(s-i)*comb(s,i) for i in range(s+1)]
        for j in range(0,8193,16384//m):
            u = comb(8192,j)%m
            for t in range(4):
                for i,bi in enumerate(b):
                    k=t+j+i
                    val=u*bi%m
                    if k not in zero and val: D[t][k]=val
        assert all(v==m//2 for row in D for v in row.values())
        var = sorted(set().union(*D))
        mat = [sum(1<<i for i,k in enumerate(var) if k in row) for row in D]
        r = rank2(mat)
        forced = [k for i,k in enumerate(var) if rank2(mat+[1<<i])==r]
        quarter_vars.update(var)
        print(n,"mod",m,"vars",len(var),"rank",r,"forced-zero layers",forced,flush=True)

    # Join both near-thirds primes on the unfolded profile. Their remaining
    # variables and the dyadic variables are disjoint, so the join is a product.
    p = 2749
    q = 2753
    v = {k:x for k,x in columns(n,p,3).items() if k not in zero}
    ks,patterns = solutions(v,p,100000)
    if 3*q<=n:
        vq = {k:x for k,x in columns(n,q,3).items() if k not in zero}
        assert set(vq)<=set(ks)
        qcols = [(ks.index(k),v) for k,v in vq.items()]
        patterns = [z for z in patterns if all(
            sum(v[t] for i,v in qcols if (z>>i)&1)%q==0 for t in range(4))]
    assert quarter_vars.isdisjoint(ks) and 0 in patterns
    union = 0
    for z in patterns: union |= z
    print(n,"thirds patterns",len(patterns),"forced thirds",
          [k for i,k in enumerate(ks) if not (union>>i)&1],
          "joint thirds/dyadic assignments",len(patterns) << (len(var)-r),flush=True)
```
