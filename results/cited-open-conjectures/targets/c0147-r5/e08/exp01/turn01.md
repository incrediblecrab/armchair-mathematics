```python
from fractions import Fraction as Fr
from functools import cache
from itertools import product
from math import prod
from collections import Counter

def partitions(n, cap, length):
    if length == 0:
        if n == 0:
            yield ()
        return
    for a in range(min(cap, n-length+1), (n+length-1)//length-1, -1):
        for rest in partitions(n-a, a, length-1):
            yield (a,) + rest

def trim(a):
    return tuple(x for x in a if x)

def dominates(a, b):
    return all(sum(a[:i]) >= sum(b[:i]) for i in range(1, len(b)+1))

@cache
def reduced(top, deficit):
    if deficit < 0:
        return ()
    if not top:
        return ((),) if deficit == 0 else ()
    out = []
    for h in range(min(deficit, top[0])+1):
        a = top[0]-h
        for tail in reduced(top[1:], deficit-h):
            if not tail or a >= tail[0]:
                out.append(trim((a,)+tail))
    return tuple(out)

@cache
def skew(top, bot, q):
    # s_{top/bot}(1,q,q^2): bot < tau < eta < top by horizontal strips.
    if len(bot) > len(top) or any(b > a for a,b in zip(top,bot)):
        return 0
    m = len(top)
    b = bot + (0,)*(m-len(bot))
    t = top + (0,)
    eranges = [range(max(t[i+1],b[i]), min(t[i],b[i-2] if i >= 2 else t[i])+1)
               for i in range(m)]
    total = 0
    for eta0 in product(*eranges):
        eta = eta0 + (0,)
        w = q**(2*(sum(top)-sum(eta)))
        for i in range(m):
            lo = max(b[i],eta[i+1])
            hi = min(eta[i],b[i-1] if i else eta[i])
            if lo > hi:
                w = 0
                break
            if q == 1:
                w *= hi-lo+1
            else:
                w *= q**(eta[i]-hi)*(q**(hi-lo+1)-1)//(q-1)
        total += w
    return total

@cache
def schur_weight(lam, nu, q):
    a,b,c = nu
    total = 0
    for B in reduced(lam[:6], sum(lam[:6])-a-b):
        w = skew(lam,B,q)
        if w:
            total += w*sum(skew(B,A,q)*skew(A,(),q)
                           for A in reduced(lam[:3],sum(lam[:3])-a))
    return total

@cache
def bracket(r,q):
    return r if q == 1 else (q**r-1)//(q-1)

@cache
def cell_b(shape,i,j,q):
    arm = shape[i]-j
    leg = sum(h >= j for h in shape[i+1:])
    return Fr(bracket(arm+3*(leg+1),q), bracket(arm+1+3*leg,q))

@cache
def psi(top,bot,q):
    # Monic Macdonald horizontal-strip branching factor.
    b = bot+(0,)*(len(top)-len(bot))
    assert all(top[i] >= b[i] >= (top[i+1] if i+1<len(top) else 0)
               for i in range(len(top)))
    cols = {j for i,h in enumerate(top) for j in range(b[i]+1,h+1)}
    return prod((cell_b(bot,i,j,q)/cell_b(top,i,j,q)
                 for i,h in enumerate(bot) if h < top[i]
                 for j in range(1,h+1) if j not in cols), start=Fr(1))

@cache
def mac_weight(top,nu,q):
    a,b,c = nu
    ans = Fr(0)
    for v in range(top[2],top[1]+1):
        u = a+b-v
        if top[1] <= u <= top[0] and v <= a <= u:
            mid = trim((u,v))
            ans += psi(top,mid,q)*psi(mid,(a,),q)
    return ans

@cache
def dual_factor(mu,q):
    return prod(bracket(h-j+1+3*sum(v >= j for v in mu[i+1:]),q)
                for i,h in enumerate(mu) for j in range(1,h+1))

def project(lam, grid, targets, q):
    active = sorted((p for p in grid if any(dominates(p,m) for m in targets)),
                    reverse=True)
    coef = {}
    for p in active:
        coef[p] = schur_weight(lam,p,q) - sum(
            val*mac_weight(top,p,q) for top,val in coef.items()
            if val and dominates(top,p))
    return {p: Fr(coef[p]) for p in targets}

starter = ((11,6,4),(5,4,3,3,2,2,1,1))
counts = Counter()
zeros = []
hits = []
smallest = {}
for n in (20,21,22):
    for length in (7,8,9):
        for lam in partitions(n,n,length):
            g,h,z = (sum(lam[r:r+3]) for r in (0,3,6))
            grid = {}
            for i,j in product(range(4),repeat=2):
                m = (g-i,h+i-j,z+j)
                if m[0] >= m[1] >= m[2] > 0:
                    grid[m] = (i,j)
            targets = [m for m,(i,j) in grid.items() if i*j and dominates(m,lam)]
            if not targets:
                continue
            counts[n,"lambda"] += 1
            at1 = project(lam,grid,targets,1)
            need2 = []
            for m,v in at1.items():
                F = v*dual_factor(m,1)
                assert F.denominator == 1
                counts[n,"pairs"] += 1
                counts[n,"positive" if F > 0 else "negative" if F < 0 else "zero"] += 1
                if (m,lam) == starter:
                    assert v == Fr(160767,49), v
                    print("starter: projection(1), F(1) =",v,F,flush=True)
                if F > 0:
                    row = (int(F),m,lam,v)
                    if n not in smallest or row < smallest[n]:
                        smallest[n] = row
                elif F == 0:
                    need2.append(m)
                else:
                    hits.append((m,lam,"negative F(1)",F))
            if need2:
                at2 = project(lam,grid,need2,2)
                for m,v in at2.items():
                    F2 = v*dual_factor(m,2)
                    assert F2.denominator == 1
                    zeros.append((m,lam,F2))
                    if F2:
                        hits.append((m,lam,"zero at 1, nonzero at 2",F2))
                    else:
                        counts[n,"zero_at_both"] += 1
    print(n, {s:counts[n,s] for s in
              ("lambda","pairs","positive","negative","zero","zero_at_both")},
          "smallest positive (F(1),mu,lambda,projection):",smallest.get(n),flush=True)
print("zero examples (mu,lambda,F(2)):",zeros[:8])
print("candidate count:",len(hits),"first candidates:",hits[:12])
```
