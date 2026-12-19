```python
from itertools import permutations
from functools import reduce
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

def core(name):
    if name == "K4":
        E = [(i,j) for i in range(4) for j in range(i+1,4)]
    elif name == "prism":
        E = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
    else:
        r = int(name[1:])
        E = [(0,i+1) for i in range(r)] + [(i+1,1+(i+1)%r) for i in range(r)]
    E = sorted(tuple(sorted(e)) for e in E)
    n = 1+max(max(e) for e in E)
    m = len(E)
    aut = []
    for q in permutations(range(n)):
        image = [tuple(sorted((q[u],q[v]))) for u,v in E]
        if all(e in E for e in image):
            aut.append(tuple(E.index(e) for e in image))
    reps, seen = [], set()
    for p in range(1<<m):
        if p not in seen:
            orbit = {sum(((p>>i)&1)<<a[i] for i in range(m)) for a in aut}
            assert not seen.intersection(orbit)
            seen.update(orbit)
            reps.append(p)
    assert len(seen) == 1<<m
    cycles = []
    for mask in range(1,1<<m):
        I = [i for i in range(m) if mask>>i & 1]
        adj = [[] for _ in range(n)]
        for i in I:
            u,v = E[i]
            adj[u].append(v)
            adj[v].append(u)
        if any(len(a) not in (0,2) for a in adj):
            continue
        hit = {E[I[0]][0]}
        stack = list(hit)
        while stack:
            for v in adj[stack.pop()]:
                if v not in hit:
                    hit.add(v)
                    stack.append(v)
        if len(hit) == len(I):
            cycles.append((mask,I))
    return n,E,reps,cycles

def extreme_rays(D, rows):
    # Intersect the nonnegative orthant with homogeneous halfspaces, using
    # integer double description. Track all tight rows for the adjacency test.
    R = [(tuple(int(i==j) for i in range(D)), ((1<<D)-1) ^ (1<<j)) for j in range(D)]
    for j,row in enumerate(rows,D):
        val = [sum(a*b for a,b in zip(row,v)) for v,_ in R]
        pos = [i for i,x in enumerate(val) if x>0]
        neg = [i for i,x in enumerate(val) if x<0]
        nxt = [(v,a | ((1<<j) if val[i]==0 else 0))
               for i,(v,a) in enumerate(R) if val[i]>=0]
        if pos and neg:
            on = [0]*j
            for i,(_,a) in enumerate(R):
                while a:
                    bit = a & -a
                    on[bit.bit_length()-1] |= 1<<i
                    a ^= bit
            full = (1<<len(R))-1
            for i in pos:
                u,au = R[i]
                for t in neg:
                    v,av = R[t]
                    common = au & av
                    if common.bit_count() < D-2:
                        continue
                    others = full ^ (1<<i) ^ (1<<t)
                    a = common
                    while a and others:
                        bit = a & -a
                        others &= on[bit.bit_length()-1]
                        a ^= bit
                    if others:
                        continue
                    w = tuple(val[i]*y-val[t]*x for x,y in zip(u,v))
                    g = reduce(gcd,w)
                    nxt.append((tuple(x//g for x in w),common | (1<<j)))
        R = nxt
    return [v for v,_ in R]

def exact_lift(A,B,K,T,L):
    rhs = [T]+[K]*(len(A)-1)
    res = linprog(np.zeros(A.shape[1]), A_ub=B, b_ub=L, A_eq=A, b_eq=rhs,
                  bounds=(0,None), method="highs-ds")
    if not res.success:
        if res.status != 2:
            raise RuntimeError(res.message)
        return None
    ids = np.flatnonzero(res.x>1e-9)
    f = [Fraction(float(res.x[i])).limit_denominator(10**6) for i in ids]
    den = lcm(*(x.denominator for x in f))
    weights = np.array([int(x*den) for x in f], dtype=object)
    assert all(weights>=0)
    assert list(A[:,ids]@weights) == [x*den for x in rhs]
    assert all(x<=y*den for x,y in zip(B[:,ids]@weights,L))
    return den

for name in ("K4","prism","W4","W5"):
    n,E,reps,C = core(name)
    m = len(E)
    V = (np.arange(1<<n)[None,:] >> np.arange(n)[:,None]) & 1
    A = np.vstack([np.ones(1<<n,dtype=int),V])
    nr = nf = shortcut = lp = 0
    denominators = set()
    flags = []
    for p in reps:
        parity = [(p>>i)&1 for i in range(m)]
        base = [2-b for b in parity]
        odd = [I for mask,I in C if (mask&p).bit_count()%2]
        rows = [tuple(int(i in I) for i in range(m)) + (-2,sum(base[i] for i in I)-7)
                for I in odd]
        rows.sort(key=lambda r:(sum(r[:-2]),r))
        R = extreme_rays(m+2,rows)
        B = np.array([V[u]^V[v]^b for (u,v),b in zip(E,parity)])
        # B is unchanged on complementing a column's branch subset.
        assert np.array_equal(B, B[:,::-1])
        for v in R:
            *d,h,z = v
            if z == 0:
                nr += 1
                assert np.any(np.all(2*h*B <= np.array(d)[:,None],axis=0))
        for v in R:
            *d,h,z = v
            if z == 0:
                continue
            nf += 1
            L = [x+z*y for x,y in zip(d,base)]
            K = h+2*z
            T = 2*K+z
            U = [x-z*b for x,b in zip(L,parity)]
            if min(U)>=0 and all(sum(U[i] for i in I)>=2*K for I in odd):
                # (U,K,0) is in the certified recession cone. The empty
                # branch subset supplies the additional z units of mass.
                shortcut += 1
            else:
                lp += 1
                den = exact_lift(A,B,K,T,L)
                if den is None:
                    flags.append((p,L,K,z))
                else:
                    denominators.add(den)
    assert nf == shortcut+lp
    print(name, "patterns",1<<m,"orbits",len(reps),"core cycles",len(C),
          "recession rays",nr,"finite vertices",nf,"empty-subset lifts",shortcut,
          "LP lifts attempted",lp,"verified lift denominators",sorted(denominators),
          "flagged",len(flags),"first flags (p,L,K,z)",flags[:5],flush=True)
```
