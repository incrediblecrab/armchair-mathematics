```python
import gzip
import pickle
import tempfile
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
from time import monotonic

import numpy as np

out = Path(tempfile.mkdtemp(prefix="whittaker20-", dir="."))
print("Numerator directory:", out, flush=True)
start = monotonic()
zero = (0, 0, 0)

def shapes(n):
    return [(n-b-c, b, c) for c in range(n//3+1)
            for b in range(c, (n-c)//2+1)]

def square_sum(s):
    return sum(x*(x-1)//2 for x in s)

def cells(s):
    for i, length in enumerate(s):
        for j in range(1, length+1):
            yield i, j, length-j, sum(y >= j for y in s[i+1:])

@cache
def vertical(s, r, sign):
    ans = []
    for I in combinations(range(3), r):
        z = tuple(x + sign*(i in I) for i, x in enumerate(s))
        if z[0] >= z[1] >= z[2] >= 0:
            ans.append(z)
    return tuple(ans)

@cache
def pieri(lo, hi, scaled):
    # Exponent pair (i,j) means the factor 1-q^i t^j.
    # Macdonald parameters on this side are (t,q).
    rows = {r for r in range(3) if lo[r] != hi[r]}
    cols = {hi[r] for r in rows}
    f = Counter()
    for shape, sign in ((hi, 1), (lo, -1)):
        for row, col, arm, leg in cells(shape):
            if scaled:
                f[leg, arm+1] += sign       # c'_hi / c'_lo
            if row not in rows and col in cols:
                f[leg+1, arm] += sign       # b_hi / b_lo on C minus R
                f[leg, arm+1] -= sign
    if not scaled:
        f = {p:e for p,e in f.items() if p[0] == 0}
        assert all(e >= 0 for e in f.values())
    return tuple((i,j,e) for (i,j),e in f.items() if e)

def magnitude(v):
    return max(int(v.max()), -int(v.min()))

def apply(v, factors, Q, T):
    a = np.zeros((Q+1, T+1), dtype=v.dtype)
    h, w = min(Q+1, v.shape[0]), min(T+1, v.shape[1])
    a[:h,:w] = v[:h,:w]
    bound = magnitude(a)
    for i,j,e in sorted(factors, key=lambda x: -x[2]):
        assert i+j > 0
        for _ in range(abs(e)):
            x,y = i,j
            while x <= Q and y <= T:
                if a.dtype != object and bound >= 1 << 61:
                    bound = magnitude(a)
                    if bound >= 1 << 61:
                        a = a.astype(object)
                source = a[:Q+1-x,:T+1-y]
                dest = a[x:,y:]
                if e > 0:
                    dest[:] = dest - source
                else:
                    dest[:] = dest + source
                bound *= 2
                if e > 0:
                    break
                x,y = 2*x,2*y
    if a.dtype != object and magnitude(a) >= 1 << 61:
        a = a.astype(object)
    return a

def add(a, b, sign):
    if a.dtype != object and magnitude(a) >= 1 << 61:
        a = a.astype(object)
    return a+b if sign == 1 else a-b

def trim(a):
    x,y = np.nonzero(a)
    assert len(x)
    a = a[:x.max()+1,:y.max()+1].copy()
    if a.dtype == object and magnitude(a) < 1 << 61:
        a = a.astype(np.int64)
    return a

def specialize(a, k, n):
    i,j = np.nonzero(a)
    exp = k*i+j
    f = np.zeros(int(exp.max())+1, dtype=object)
    np.add.at(f, exp, a[i,j].astype(object))
    for _ in range(n):
        f = np.cumsum(f)
    assert all(x == 0 for x in f[-n:]), ("not divisible", k, n)
    return f[:-n]

one = np.ones((1,1), dtype=np.int64)
levels = {0:{(zero,zero):one}}
pair_count = 0
for n in range(1,21):
    level = levels[n] = {}
    k2pos = 0
    for b in range(n//2, -1, -1):
        rho = (n-b,b,0)
        r = 2 if b else 1
        beta = tuple(x-(i<r) for i,x in enumerate(rho))
        alternatives = tuple((alpha,pieri(beta,alpha,False))
                             for alpha in vertical(beta,r,1) if alpha != rho)
        for sig in shapes(n):
            if sig[0] > rho[0]:
                continue
            # q-degree <= n(sig). For t-degree, superization (2.6)
            # bounds J by n+n(lambda); Delta_t contributes at most n(mu).
            Q = sig[1]+2*sig[2]
            T = n + square_sum(sig) + square_sum(rho)
            a = np.zeros((Q+1,T+1), dtype=np.int64)
            for tau in vertical(sig,r,-1):
                prev = levels[n-r].get((beta,tau))
                if prev is not None:
                    a = add(a,apply(prev,pieri(tau,sig,True),Q,T),1)
            # Eliminate every non-leading W_alpha in e_r W_beta.
            for alpha,fac in alternatives:
                if sig[0] > alpha[0] or sig[2] < alpha[2]:
                    continue
                shift = alpha[2]
                if shift:
                    assert shift == 1
                    ar = tuple(x-1 for x in alpha)
                    sr = tuple(x-1 for x in sig)
                    prev = levels[n-3][ar,sr]
                    f = fac + tuple((2-i,sig[i],1) for i in range(3))
                else:
                    prev = level[alpha,sig]
                    f = fac
                a = add(a,apply(prev,f,Q,T),-1)
            a = level[rho,sig] = trim(a)
            if rho == sig:
                diag = tuple((leg,arm+1,1) for _,_,arm,leg in cells(sig))
                assert np.array_equal(a,trim(apply(one,diag,Q,T)))
            else:
                assert not a[0].any()
            if b == 0:
                col = apply(one,tuple((0,j,1) for j in range(1,n+1)),0,T)
                assert a.shape[0] == Q+1 and not a[:Q].any()
                assert np.array_equal(a[Q:Q+1],trim(col))
            c = specialize(a,2,n)
            assert c[-1] == 1 and len(c)-1 == 2*Q+square_sum(rho)
            if min(c) < 0:
                d = next(d for d,v in enumerate(c) if v < 0)
                print("CANDIDATE rho,sigma,k,d,value:",rho,sig,2,d,c[d],flush=True)
            k2pos += sum(v > 0 for v in c)
    with gzip.open(out / f"degree{n:02}.pkl.gz","wb") as fd:
        pickle.dump(level,fd,protocol=5)
    levels.pop(n-3,None)
    pair_count += len(level)
    print("n,pairs,k=2 positive coefficients,elapsed:",
          n,len(level),k2pos,round(monotonic()-start,2),flush=True)
print("All dominated nonempty reduced pairs:",pair_count,flush=True)
```
