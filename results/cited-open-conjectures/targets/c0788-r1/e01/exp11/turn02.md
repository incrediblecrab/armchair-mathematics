```python
from itertools import product
from math import gcd, lcm
from functools import lru_cache
from collections import Counter
import time
import numpy as np

def screen(n, u, budget):
    start = time.monotonic()
    m, eps = n//6, (u-1)//(n//6)
    d = (1,2,3,1,2,3)
    y = (1,2,3,u,2*u,3*u)
    C = tuple(min(4*n//5,n//v) for v in d)
    T = 2*n+1
    ds = tuple(t for t in range(1,n+1) if n%t == 0)
    assert gcd(u,n) == 1 and len({v%n for v in y}) == 6
    # Once the first four counts are fixed, the last two are unique, if feasible.
    z = np.indices(tuple(c+1 for c in C[:4]),dtype=np.int32).reshape(4,-1)
    r = n-z.sum(axis=0)
    v = (-pow(u,-1,n)*(np.array(y[:4])@z)-2*r)%n
    ok = (v<=C[5]) & (r-v>=0) & (r-v<=C[4])
    K = np.vstack([z[:,ok], (r-v)[ok], v[ok]]).astype(np.int16)
    J = K[1]+K[4]+2*(K[2]+K[5])
    B = K[3]+2*K[4]+3*K[5]
    assert np.all((J%m==0)&(J//m<=10)&((J//m+eps*B)%6==0))
    M = K.shape[1]
    ALL = (1<<M)-1
    def mask(x):
        return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

    # A row mask for each minimum length, valid for every admissible stride.
    # E: the base sum can be made 0 modulo h, regardless of starts and strides.
    # F: the row alone excludes t as the stabilizer index of the total sumset.
    E,F = [],[]
    for i,di in enumerate(d):
        ei,fi = [],[]
        k = K[i].astype(np.int32)
        lo = k*(k-1)//2
        for L in range(C[i]+1):
            w = k*(L-k)
            ei.append({h: mask((k<=L)&(di*k%h==0)&
                               (((-lo)%(h//gcd(h,di)))<=w)) for h in ds})
            fi.append({t: (mask((k<=L)&(w>=t//gcd(t,di)-1))
                           if L*lcm(t,di)>n else 0) for t in ds[1:]})
        E.append(ei); F.append(fi)
    # If t is the stabilizer index, the projected sumset mod t is aperiodic.
    # But F guarantees a whole nontrivial subgroup coset as a projected
    # row sumset: t cannot divide d*b by the period bound, and the index
    # interval covers a full period modulo t. Thus this t is impossible.
    need = {h: tuple(t for t in ds[1:] if h%t) for h in ds}
    def witness(L):
        e = [ei[l] for ei,l in zip(E,L)]
        f = [fi[l] for fi,l in zip(F,L)]
        fit = ALL
        for a in e:
            fit &= a[1]
        if not fit:
            return 0
        excl = {}
        for t in ds[1:]:
            a,b,c,g,j,k = (f0[t] for f0 in f)
            excl[t] = a|b|c|g|j|k
        for h in ds:
            p = fit
            for t in need[h]:
                p &= excl[t]
                if not p: break
            if p and h != 1:
                for a in e:
                    p &= a[h]
                    if not p: break
            if p: return h
        return 0

    @lru_cache(None)
    def count(widths, s):
        if not widths: return int(s==0)
        if s<0 or s>sum(widths): return 0
        return sum(count(widths[1:],s-j) for j in range(min(widths[0],s)+1))
    def volume(A,Z):
        return count(tuple(sorted(b-a for a,b in zip(A,Z))),T-sum(A))

    solved = Counter()
    unresolved = []
    missing = nodes = 0
    stack = [((1,)*6,C)]
    total = volume(*stack[0])
    while stack:
        if nodes%256 == 0 and time.monotonic()-start > budget:
            break
        A,Z = stack.pop()
        sa,sz = sum(A),sum(Z)
        if sa>T or sz<T: continue
        A,Z = (tuple(max(a,T-sz+b) for a,b in zip(A,Z)),
               tuple(min(b,T-sa+a) for a,b in zip(A,Z)))
        nodes += 1
        h = witness(A)
        if h:
            solved[h] += volume(A,Z)
        elif A==Z:
            missing += 1
            if len(unresolved)<8: unresolved.append(A)
        else:
            i = max(range(6), key=lambda i:(Z[i]-A[i],-d[i]))
            mid = (A[i]+Z[i])//2
            stack.append((A, Z[:i]+(mid,)+Z[i+1:]))
            stack.append((A[:i]+(mid+1,)+A[i+1:], Z))
    pending = sum(volume(a,b) for a,b in stack)
    assert sum(solved.values())+missing+pending == total
    print("n,u,profiles,total-positive-lengths:",n,u,M,total,
          "all-start/all-stride certified by h:",dict(sorted(solved.items())),
          "uncertified:",missing,"not visited:",pending,
          "first uncertified:",unresolved,"nodes:",nodes,
          "seconds:",round(time.monotonic()-start,2),flush=True)

for n,u,budget in [(24,5,45),(36,7,80),(36,-5,80),(48,-7,60)]:
    screen(n,u,budget)
```
