```python
from pathlib import Path
from tempfile import mkdtemp
import sys

work = Path(mkdtemp(prefix="wilson15-"))
module = work / "pieri15.py"
module.write_text(r'''
from collections import Counter
from functools import cache
from itertools import accumulate, groupby
from math import factorial
from pathlib import Path
import numpy as np

N = 15

@cache
def parts(n, cap=15):
    if not n:
        return ((),)
    return tuple((i,) + z for i in range(min(n, cap), 0, -1)
                 for z in parts(n-i, i))

def dominated(x, y):
    X, Y = tuple(accumulate(x)), tuple(accumulate(y))
    return all(a <= (Y[i] if i < len(Y) else sum(y)) for i, a in enumerate(X))

def cells(x):
    return [(v-j, sum(w >= j for w in x[i+1:])+1)
            for i, v in enumerate(x) for j in range(1, v+1)]

def bounds(x):
    c = cells(x)
    return sum(a for a,b in c), sum(b for a,b in c)

@cache
def strips(x, r):
    groups = tuple((v, sum(1 for _ in run)) for v,run in groupby(x))
    def visit(i, left, prefix):
        if i == len(groups):
            yield prefix + (1,)*left
            return
        v, count = groups[i]
        for j in range(min(left, count)+1):
            yield from visit(i+1, left-j, prefix+(v+1,)*j+(v,)*(count-j))
    return tuple(visit(0, r, ()))

@cache
def pieri_factors(x, y):
    # e_r P_x: product of b_y(c)/b_x(c) over changed columns,
    # excluding all changed rows.
    old = x + (0,)*(len(y)-len(x))
    cols = {v for u,v in zip(old,y) if u != v}
    f = Counter()
    for i, u in enumerate(x):
        if y[i] != u:
            continue
        for j in cols:
            if j > u:
                continue
            a = u-j
            l = sum(v >= j for v in x[i+1:])
            L = sum(v >= j for v in y[i+1:])
            f[a,L+1] += 1
            f[a+1,l] += 1
            f[a+1,L] -= 1
            f[a,l+1] -= 1
    return tuple((a,b,k) for (a,b),k in f.items() if k)

# In Vandermonde extraction a permutation must satisfy pi(i)>=i-lambda_i.
# Assigning its images from the last row upwards gives at most
# prod_i (lambda_i+1) <= 2^N permutations. For each, (2.5) gives at
# most N! unsigned fillings and 2^N choices of signs.
S = 72
assert 4**N * factorial(N) < 1 << (S-1)

class Engine:
    def __init__(self, D, B):
        self.W = D+1
        self.H = B+1
        self.T = S*self.W*self.H
        self.mask = (1 << self.T)-1
        self.bias = (self.mask//((1<<S)-1)) << (S-1)
        self.rows = {(): {(): 1}}

    def shifts(self, factors):
        f = Counter()
        for a,b,k in factors:
            f[S*(a+self.W*b)] += k
        ops = []
        for u,k in f.items():
            assert u > 0
            if u >= self.T:
                continue
            if k > 0:
                ops.extend([-u]*k)
            elif k < 0:
                # (1-z)^(-1) = (1+z)(1+z^2)(1+z^4)... at finite precision.
                v = u
                while v < self.T:
                    ops.extend([v]*(-k))
                    v *= 2
        return ops

    def apply(self, x, ops):
        mask = self.mask
        for v in ops:
            if v < 0:
                x = (x - (x << -v)) & mask
            else:
                x = (x + (x << v)) & mask
        return x

    def P(self, mu):
        if mu in self.rows:
            return self.rows[mu]
        r = len(mu)
        x = tuple(u-1 for u in mu if u > 1)
        row = {}
        for lam,v in self.P(x).items():
            for z in strips(lam,r):
                row[z] = row.get(z,0) + v
        for y in strips(x,r):
            if y == mu:
                continue
            assert y < mu
            ops = self.shifts(pieri_factors(x,y))
            for z,v in self.P(y).items():
                row[z] = row.get(z,0) - self.apply(v,ops)
        row = {z:w for z,v in row.items() if (w := v & self.mask)}
        assert row[mu] == 1
        self.rows[mu] = row
        return row

    def integral(self, mu):
        D,B = bounds(mu)
        assert D < self.W and B < self.H
        targets = tuple(z for z in parts(sum(mu)) if dominated(z,mu))
        ops = self.shifts((a,b,1) for a,b in cells(mu))
        row = self.P(mu)
        A = np.empty((len(targets),B+1,D+1), dtype=np.int64)
        dt = np.dtype([("lo","<i8"),("hi","u1")])
        for i,z in enumerate(targets):
            v = (self.apply(row.get(z,0), ops) + self.bias) & self.mask
            buf = v.to_bytes(self.T//8, "little")
            digits = np.frombuffer(buf, dtype=dt).reshape(self.H,self.W)[:B+1,:D+1]
            lo,hi = digits["lo"],digits["hi"]
            if not np.all(hi == 128-(lo < 0).astype(np.int16)):
                raise ArithmeticError(("generic coefficient exceeds int64",mu,z))
            A[i] = lo
        # Integral-form inversion and specialization P_mu(q,q)=s_mu.
        assert np.array_equal(A, (-1)**sum(mu)*A[:,::-1,::-1])
        qeqt = np.zeros((len(targets), D+B+1), dtype=object)
        for b in range(B+1):
            qeqt[:,b:b+D+1] += A[:,b,:]
        assert not np.any(qeqt[1:]) and targets[0] == mu
        return targets,A

def save(work, mu, A):
    np.savez_compressed(Path(work)/("J_"+"_".join(map(str,mu))+".npz"), A=A)

def quotient(A, m):
    L,H,W = A.shape
    B,D = H-1,W-1
    num = np.zeros((L,m*B+D+1), dtype=object)
    for b in range(H):
        start = (B-b)*m
        num[:,start:start+W] += A[:,b,:]
    # Taylor coefficients of (q-1)^(-N), exact Python integers.
    v = (-1)**N * num
    for _ in range(N):
        v = np.cumsum(v,axis=1,dtype=object)
    assert not np.any(v[:,-N:]), ("inexact division",m)
    v = v[:,:-N]
    assert np.array_equal(v,v[:,::-1])
    return v
''', encoding="ascii")

sys.path.insert(0,str(work))
import pieri15 as p
import numpy as np
from time import monotonic

mu = (6,4,3,2)
D,B = p.bounds(mu)
print("workspace", work, "D,B", D,B, flush=True)
t0 = monotonic()
engine = p.Engine(D,B)
targets,A = engine.integral(mu)
p.save(work,mu,A)
v = p.quotient(A,1)
bad = np.argwhere(v < 0)
active = [i for i in range(len(targets)) if np.any(v[i])]
maxima = [i for i in active if not any(j != i and p.dominated(targets[i],targets[j])
                                        for j in active)]
strict = v[1:]
print("k=-1 shift",B,"strictly dominated targets",len(strict),
      "identically zero",sum(not np.any(row) for row in strict),
      "positive/zero/negative scalar coefficients",
      int(np.sum(strict>0)),int(np.sum(strict==0)),int(np.sum(strict<0)))
for i in maxima:
    nz = np.flatnonzero(v[i])
    print("dominance-maximal survivor",targets[i],"first degree",int(nz[0]),
          "coefficients through last degree",list(v[i,int(nz[0]):int(nz[-1])+1]))
if len(bad):
    i,d = map(int,bad[0])
    print("candidate (mu,k,lambda,d), shift, signed coefficient:",
          (mu,-1,targets[i],d),B,v[i,d])
print("cached Pieri rows",len(engine.rows),"elapsed seconds",round(monotonic()-t0,2))
```
