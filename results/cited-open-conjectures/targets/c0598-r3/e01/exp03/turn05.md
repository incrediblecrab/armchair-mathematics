```python
from math import isqrt
from time import monotonic
from collections import Counter
import numpy as np
from sympy import primerange, primitive_root, factorint

K = 96
limit = 4*(K-2)**2
start = monotonic()
counts = Counter()
unresolved = []
record = None
last = 953  # all smaller primes already covered at their full target s_max+2

def labels(x, y, inv, p):
    x, y = x % p, y % p
    return np.where(x == 0, p, y*inv[x] % p)

def check_frame(p, D, inv, q, E, F, a):
    t = a*q % p
    chords = labels(E[0]+t*F[0], E[1]+t*F[1], inv, p)
    assert not np.isin(chords, D).any()

def fallback(p, D, inv, k, edge_count, budget=2000000):
    allowed = set(map(int,D))
    rays = [(0,1) if d == p else (1,int(d)) for d in D[:edge_count]]
    P = [(0,0)]
    work = 0

    def adjacent(v,w):
        dx = (v[0]-w[0]) % p
        return dx == 0 or (v[1]-w[1])*int(inv[dx]) % p in allowed

    def walk():
        nonlocal work
        if len(P) == k:
            return True
        x,y = P[-1]
        for dx,dy in rays:
            for t in range(1,p):
                work += 1
                if work > budget:
                    raise TimeoutError
                v = ((x+t*dx) % p, (y+t*dy) % p)
                if any(adjacent(v,w) for w in reversed(P[:-1])):
                    continue
                P.append(v)
                if walk():
                    return True
                P.pop()
        return False

    try:
        for edge in rays:
            P.append(edge)
            if walk():
                assert len(set(P)) == k
                assert all(adjacent(P[i],P[j]) == (j == i+1)
                           for i in range(k) for j in range(i+1,k))
                return "found", P
            P.pop()
        return "exhausted", None
    except TimeoutError:
        return "budget", None

for p in map(int, primerange(961,limit+1)):
    if monotonic()-start > 245:
        break
    n = p-1
    S = 1+2*isqrt(p)
    k = S+2 if p <= 4096 else min(K,S+2)
    m = S-2
    h = int(primitive_root(p))
    # Block power table; all int32 products below are < p^2 < 2^31.
    B = 128
    lo = np.array([pow(h,i,p) for i in range(B)], dtype=np.int32)
    hi = np.array([pow(h,j,p) for j in range(0,n,B)], dtype=np.int32)
    exp = ((hi[:,None]*lo) % p).ravel()[:n]
    log = np.zeros(p,dtype=np.int32)
    log[exp] = np.arange(n,dtype=np.int32)
    inv = np.zeros(p,dtype=np.int32)
    inv[1:] = exp[(-log[1:]) % n]
    A = np.arange(k,dtype=np.int32)
    X,Y = (A+1)//2, A//2
    q = np.unique(np.concatenate([(Y[i+2:]-Y[i])*inv[X[i+2:]-X[i]] % p
                                  for i in (0,1)]))
    assert 0 not in q and len(q) <= k-2
    iq = inv[q]

    # Reflecting (x,y) -> (y,x) swaps g and g^-1 for every s simultaneously.
    units = np.ones(n//2,dtype=bool)
    for d in factorint(n):
        units[::int(d)] = False
    U = np.flatnonzero(units).astype(np.int32)
    counts["new_primes"] += 1
    counts["new_roots"] += 2*len(U)
    last = p
    if len(q)*m < n:
        counts["counting_bound"] += 2*len(U)
        continue
    powers = np.arange(m,dtype=np.int32)

    def direction_set(e):
        return np.concatenate((np.array([0,p],dtype=np.int32),
                               exp[(e*powers) % n]))

    for off in range(0,len(U),1024):
        u = U[off:off+1024]
        L = np.sort((u[:,None]*log[q]) % n, axis=1)
        gap = np.maximum(np.diff(L,axis=1).max(axis=1), n+L[:,0]-L[:,-1])
        valid = gap > m
        counts["standard_frame"] += 2*int(valid.sum())
        if valid.any() and (record is None or k > record[0]):
            i = int(valid.argmax())
            e = pow(int(u[i]),-1,n)
            row = L[i]
            j = int(np.argmax(np.diff(np.append(row,row[0]+n))))
            a = int(exp[(-e*(int(row[j])+1)) % n])
            check_frame(p,direction_set(e),inv,q,(1,0),(0,1),a)
            record = (k,p,int(exp[e]),S,(1,0),(0,1),a)

        for ui in u[~valid]:
            e = pow(int(ui),-1,n)
            g = int(exp[e])
            D = direction_set(e)
            vx = (D != p).astype(np.int32)
            vy = np.where(D == p,1,D)
            solved = False
            for ei,fi in [(0,2),(2,0),(1,2),(2,1),(0,3),(3,0),(1,3),
                          (3,1),(2,3),(3,2),(1,0)]:
                ex,ey,fx,fy = map(int,(vx[ei],vy[ei],vx[fi],vy[fi]))
                den = (vx*fy-vy*fx) % p
                num = (ex*vy-ey*vx) % p
                z = (den != 0) & (num != 0)
                slopes = num[z]*inv[den[z]] % p
                assert len(slopes) == m
                bad = np.zeros(p,dtype=bool)
                bad[0] = True
                bad[(slopes[:,None]*iq) % p] = True
                if bad.all():
                    continue
                a = int(bad.argmin())
                check_frame(p,D,inv,q,(ex,ey),(fx,fy),a)
                counts["other_first_four_frame"] += 2
                if record is None or k > record[0]:
                    record = (k,p,g,S,(ex,ey),(fx,fy),a)
                solved = True
                break
            if solved:
                continue
            counts["no_first_four_frame"] += 2
            top = S
            while top >= 4:
                target = min(k,top+2)
                result,P = fallback(p,D[:top],inv,target,4)
                if result != "found":
                    result,P = fallback(p,D[:top],inv,target,top)
                if result != "found":
                    unresolved.append((p,g,top,target,result))
                    break
                edge_labels = [p if x == xx else (yy-y)*int(inv[(xx-x)%p]) % p
                               for (x,y),(xx,yy) in zip(P,P[1:])]
                bottom = max(4,1+max(D.tolist().index(d) for d in edge_labels))
                top = bottom-1
            if top < 4:
                counts["covered_by_DFS"] += 2

print("Additional maximal-set screen, counting inverse primitive roots separately:",dict(counts))
print("Completed through prime",last,"; next prime within target range:",
      next(iter(primerange(last+1,limit+1)),None))
print("Coverage target: all k for p<=4096; k<=96 thereafter; k>s+2 uses the line cop strategy.")
print("Unresolved representatives (each also stands for its inverse):",unresolved[:20],
      "total",len(unresolved))
print("Verified staircase certificate (k,p,g,s,E,F,a):",record)
```
