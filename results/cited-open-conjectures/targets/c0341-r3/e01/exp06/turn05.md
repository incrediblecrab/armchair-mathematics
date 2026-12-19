```python
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

# Seek one small rim-pair certificate for BOTH ladder heights in each
# residue class of s. A shift d and d-N0 coincide at the base size.
# Splitting their mass equally balances parity automatically at larger sizes.
def links(t, extra, m):
    for i in range(m):
        yield 3*i, 3*i, t-3+int(i%3 == 2)
        yield 3*i+2, 3*i+1, t+extra-1

def common(N, a, d, x, y):
    def inside(j):
        j %= N
        return not j%2 and j < N-1
    return sum(inside(x-u) and inside(y-u-d) for u in range(a,N,9))

def base(s0, extras):
    N = 9*s0
    t = (N-1)//2
    cols = [(a,d) for a in range(9) for d in range(N)]
    eq = [[int(a==i) for a,d in cols] for i in range(9)]
    eq += [[int((a+d)%9==i) for a,d in cols] for i in range(9)]
    rows, rhs = [], []
    for extra in extras:
        for x,y,n in links(t,extra,3):
            c = [common(N,a,d,x,y) for a,d in cols]
            rows.append(c if n%2 else [-v for v in c])
            rhs.append(n//2 if n%2 else n//2-t)
    c = [min(d,N-d) for a,d in cols]
    lp = linprog(c,A_eq=eq,b_eq=[1]*18,A_ub=rows,b_ub=rhs,method="highs")
    if not lp.success:
        return None
    r = milp(c, integrality=np.ones(len(c)), bounds=Bounds(0,1),
             constraints=[LinearConstraint(eq,1,1),
                          LinearConstraint(rows,-np.inf,rhs)],
             options={"time_limit":12})
    v = lp.x if r.x is None else r.x
    p = [(a,d,F(float(z)).limit_denominator(10000))
         for (a,d),z in zip(cols,v) if z>1e-8]
    assert all(sum(z for a,d,z in p if a==i)==1 for i in range(9))
    assert all(sum(z for a,d,z in p if (a+d)%9==i)==1 for i in range(9))
    for extra in extras:
        for x,y,n in links(t,extra,3):
            C = sum(z*common(N,a,d,x,y) for a,d,z in p)
            assert (C if n%2 else t-C) <= n//2
    return p

def take(mask,n):
    assert mask.bit_count() >= n
    ans = 0
    for _ in range(n):
        low = mask & -mask
        mask ^= low
        ans |= low
    return ans

def check(s0,p,s,extra):
    N0,N = 9*s0,9*s
    t,h = (N-1)//2,(N-1)//2+extra
    M = 2*lcm(*(v.denominator for _,_,v in p))
    size = M*t
    starts = [[0]*N for _ in range(2)]
    offset = 0
    for a,d,v in p:
        count = int(M*v/2)
        for u in range(a,N,9):
            for shift in (d,d-N0):
                mask = ((1<<count)-1)<<offset
                offset += count
                starts[0][u] |= mask
                starts[1][(u+shift)%N] |= mask
    assert offset == M*N
    U = (1<<offset)-1
    top,bottom = [[sum(layer[(x-2*j)%N] for j in range(t)) for x in range(N)]
                  for layer in starts]
    for layer in (top,bottom):
        assert all(A.bit_count()==size and not A&layer[(i+1)%N]
                   for i,A in enumerate(layer))

    def fill(A,B,n):
        C = A&B
        goal = ((A&~B)|take(U&~(A|B),C.bit_count())) if n%2 else B
        path = [A]
        for j in range(n//2):
            r = min(M,(A&~goal).bit_count())
            E = (A^take(A&~goal,r))|take(goal&~A,r)
            path.extend((take(U&~(A|E),size),E))
            A = E
        assert A == goal
        if n%2: path.append(B)
        assert len(path)==n+1 and path[-1]==B
        assert all(z.bit_count()==size for z in path)
        assert all(not a&b for a,b in zip(path,path[1:]))
        return path

    for x,y,n in links(t,extra,3*s):
        A,B = top[x],bottom[y]
        C = (A&B).bit_count()
        C0 = sum(v*common(N0,a,d,x%9,y%9) for a,d,v in p)
        assert C == M*(C0 + 9*((s-s0)//4))
        assert (C if n%2 else size-C) <= M*(n//2)
        if s<=7:
            path = fill(A,B,n)
            if x!=y:
                f = [top[x-1]]+path+[bottom[y+1]]
                assert len(f)==h+2
                # Actual ladder labels are f[j+b], 0<=j<=h, b=0,1.
                assert all(not f[j]&f[j+1] for j in range(h+1))
                assert all(not f[j+b]&f[j+1+b] for j in range(h) for b in (0,1))
                assert not (top[x-2]&f[0] or f[1]&top[(x+1)%N]
                            or bottom[y-1]&f[h] or f[h+1]&bottom[(y+2)%N])
    return M

for s0 in (1,3):
    joint = base(s0,(1,2))
    cases = [((1,2),joint)] if joint else [((e,),base(s0,(e,))) for e in (1,2)]
    for extras,p in cases:
        assert p is not None
        for extra in extras:
            for s in range(s0,32,4):
                M = check(s0,p,s,extra)
        print("base",s0,"heights t+",extras,"M",M,
              "base shifts per residue",
              [[(d,str(v)) for a,d,v in p if a==i] for i in range(9)],
              "verified through s",s,flush=True)
```
