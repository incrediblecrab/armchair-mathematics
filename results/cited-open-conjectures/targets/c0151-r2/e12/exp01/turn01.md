```python
from itertools import combinations
from fractions import Fraction as Q
from collections import Counter
import numpy as np
from scipy.optimize import linprog

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def decode(h, n):
    a = [0]*n
    for k, (i,j) in enumerate(combinations(range(n), 2)):
        if h >> k & 1:
            a[i] |= 1 << j
            a[j] |= 1 << i
    return tuple(a)

def omegas(a):
    w = [0]*(1 << len(a))
    for s in range(1, len(w)):
        b = s & -s
        t = s ^ b
        w[s] = max(w[t], 1 + w[t & a[b.bit_length()-1]])
    return w

def canonical(a):
    n = len(a)
    twins = [sum(1 << j for j in range(n)
                 if not ((a[i]^a[j]) & ~((1<<i)|(1<<j)))) for i in range(n)]
    def visit(P):
        while True:
            out = []
            for c in P:
                i = (c & -c).bit_length()-1
                if c & ~twins[i] == 0:
                    out.extend(1<<v for v in bits(c))
                    continue
                groups = {}
                for v in bits(c):
                    key = tuple((a[v]&d).bit_count() for d in P)
                    groups[key] = groups.get(key, 0) | (1<<v)
                out.extend(groups[k] for k in sorted(groups))
            if len(out) == len(P):
                break
            P = out
        cells = [(c.bit_count(),k,c) for k,c in enumerate(P) if c & (c-1)]
        if not cells:
            order = [c.bit_length()-1 for c in P]
            return sum(((a[u]>>v)&1)<<i for i,(u,v) in enumerate(combinations(order,2)))
        _,k,c = min(cells)
        todo, ans = c, None
        while todo:
            b = todo & -todo
            todo &= ~twins[b.bit_length()-1]
            val = visit(P[:k]+[b,c^b]+P[k+1:])
            ans = val if ans is None else min(ans,val)
        return ans
    return visit([(1<<n)-1])

def has_triangle(a, s):
    while s:
        b = s & -s
        s ^= b
        t = s & a[b.bit_length()-1]
        while t:
            b = t & -t
            t ^= b
            if t & a[b.bit_length()-1]:
                return True
    return False

# Remove a minimum-degree vertex v, then saturate the parent. Every edge
# added to the parent lies inside S=N(v): any other nonedge already had a
# common triangle not using v. Reverse by hitting the parent's K4s in S.
def extend(parents, n):
    p = n-1
    pairs = list(combinations(range(p),2))
    eid = {e:i for i,e in enumerate(pairs)}
    seen, ans = set(), set()
    for h in parents:
        a0 = decode(h,p)
        w = omegas(a0)
        twins = [(i,j) for i,j in pairs
                 if not ((a0[i]^a0[j]) & ~((1<<i)|(1<<j)))]
        fours = [s for s in range(1<<p) if s.bit_count()==4 and w[s]==4]
        edges4 = [[eid[e] for e in combinations(bits(s),2)] for s in fours]
        kill = [sum(1<<q for q,es in enumerate(edges4) if e in es)
                for e in range(len(pairs))]
        for S in range(1<<p):
            k = S.bit_count()
            if 4*k > 3*n or any((S>>j)&1 and not (S>>i)&1 for i,j in twins):
                continue
            if any(a0[i].bit_count()+((S>>i)&1)<k or
                   (not (S>>i)&1 and w[a0[i]&S]<3) for i in range(p)):
                continue
            a = [d | (((S>>i)&1)<<p) for i,d in enumerate(a0)] + [S]
            def hit(alive, frozen):
                if alive:
                    q = (alive & -alive).bit_length()-1
                    for e in edges4[q]:
                        i,j = pairs[e]
                        if not (frozen>>e)&1 and min(a[i].bit_count(),a[j].bit_count())>k:
                            a[i] ^= 1<<j
                            a[j] ^= 1<<i
                            hit(alive & ~kill[e], frozen)
                            a[i] ^= 1<<j
                            a[j] ^= 1<<i
                        frozen |= 1<<e
                    return
                key = tuple(a)
                if key in seen:
                    return
                if any(not has_triangle(a, a[i]&a[j])
                       for i in range(n) for j in range(i)
                       if not (a[i]>>j)&1):
                    return
                seen.add(key)
                ans.add(canonical(key))
            hit(sum(1<<q for q,s in enumerate(fours) if s&S==s), 0)
    return ans

parents = {63}  # K4
for n in range(5,12):
    parents = extend(parents,n)
    hard = []
    for h in sorted(parents):
        a = decode(h,n)
        w = omegas(a)
        allv = (1<<n)-1
        if w[-1]==4 and not any((w[s]<=1 and w[s^allv]<=3) or
                                 (w[s]<=2 and w[s^allv]<=2)
                                 for s in range(1<<n)):
            hard.append(h)
    print("order, saturated, neither partition:", n,len(parents),len(hard),flush=True)

def false_twins(h):
    a = decode(h,11)
    return len(set(a)) != 11

hard.sort(key=lambda h:(false_twins(h),h))
print("twin-free masks:", " ".join(f"{h:x}" for h in hard if not false_twins(h)),flush=True)
print("false-twin masks:", " ".join(f"{h:x}" for h in hard if false_twins(h)),flush=True)

def clip(A):
    n = len(A)
    I = np.eye(n,dtype=np.int64)
    rows = list(I) + list(1-4*I)
    def tangent(i,t):
        a,b = t.numerator,t.denominator
        rows.append(16*(b-a)**2*A[i]-9*b*b*I[i]-9*b*(b-2*a))
    for i in range(n):
        for t in (Q(0),Q(1,16),Q(1,8),Q(3,16),Q(1,4)):
            tangent(i,t)
    for it in range(8):
        P = np.array(rows)
        scale = np.max(abs(P),axis=1)
        res = linprog([0]*n+[-1], A_ub=np.column_stack((-P/scale[:,None],np.ones(len(P)))),
                      b_ub=np.zeros(len(P)),A_eq=[[1]*n+[0]],b_eq=[1],
                      bounds=[(0,None)]*n+[(None,None)],method="highs")
        assert res.success, res.message
        if res.x[-1] <= 1e-9:
            y = [Q(float(max(0,-v))).limit_denominator(10**8)/int(k)
                 for v,k in zip(res.ineqlin.marginals,scale)]
            if any(y) and all(sum(v*int(p) for v,p in zip(y,col))<=0 for col in P.T):
                return "empty-exact", P, None
            return "dual-unresolved", P, None
        w = np.rint(res.x[:-1]*10**7).astype(np.int64)
        N = int(w.sum())
        bad = [i for i in range(n) if 16*(N-int(w[i]))*int(A[i]@w)<=9*N*N]
        if min(w)>0 and not bad:
            return "strict-witness", P, w
        for i in bad:
            tangent(i,Q(int(w[i]),N).limit_denominator(512))
    return "nonlinear-unresolved", P, None

# Lift W=xx^T, normalize sum(W)=1. Every admissible W satisfies P W >= 0.
# A nonnegative LP dual rounded to ANY nonnegative rational still gives a
# rigorous bound by the largest coefficient after adding its constraints.
def residual_bound(A,P,w):
    n = len(A)
    x = w/w.sum()
    z = np.sqrt(x)
    ev,U = np.linalg.eigh(A*z[:,None]*z)
    F = float(np.maximum(ev,0)@np.maximum(ev,0))
    q = 128
    H = np.rint(q*U*np.sqrt(np.maximum(-ev,0))/z[:,None]).astype(np.int64)
    K = H @ H.T
    i,j = np.triu_indices(n)
    r = np.maximum((q*q*A+K)**2,K**2)[i,j]  # either state of every optional edge
    L = np.zeros((len(P),n,len(r)),dtype=np.int64)
    for k,(u,v) in enumerate(zip(i,j)):
        if u==v:
            L[:,u,k] = 2*P[:,u]
        else:
            L[:,u,k] = P[:,v]
            L[:,v,k] = P[:,u]
    L = L.reshape(-1,len(r))
    scale = np.maximum(1,np.max(abs(L),axis=1))
    res = linprog(-r.astype(float)/q**4,A_ub=-L/scale[:,None],b_ub=np.zeros(len(L)),
                  A_eq=[np.ones(len(r))],b_eq=[1],bounds=(0,None),method="highs")
    assert res.success,res.message
    D = 1<<42
    y = np.rint(D*np.maximum(-res.ineqlin.marginals,0)/scale).astype(np.int64)
    corr = y.astype(object) @ L.astype(object)
    ub = Q(max(int(v)*D+int(c)*q**4 for v,c in zip(r,corr)), D*q**4)
    return F,ub

counts = Counter()
misses = []
best = None
for h in hard:
    a = decode(h,11)
    A = np.array([[(v>>j)&1 for j in range(11)] for v in a],dtype=np.int64)
    status,P,w = clip(A)
    kind = "twins" if false_twins(h) else "twin-free"
    counts[kind,status] += 1
    if w is None:
        continue
    F,ub = residual_bound(A,P,w)
    counts[kind,"PSD-cell-pass" if ub<=Q(9,16) else "PSD-cell-unresolved"] += 1
    if ub>Q(9,16):
        misses.append((f"{h:x}",round(float(ub),8)))
    if best is None or F>best[0]:
        best = (F,f"{h:x}",w.tolist(),ub)
    if F>9/16-1e-12:
        import sympy as sp
        N = int(w.sum())
        poly = (sp.Matrix(A.tolist())*sp.diag(*map(int,w))).charpoly().as_poly()
        ints = poly.intervals(eps=sp.Rational(1,10**18))
        lo = sum(m*l*l for (l,u),m in ints if l>0)
        hi = sum(m*u*u for (l,u),m in ints if u>0)
        print("candidate check",hex(h),w.tolist(),N,poly,ints,lo,hi,9*N*N,"/16",flush=True)
print("counts:",sorted(counts.items()))
print("cell bounds above target (not counterexamples):",misses)
print("largest point F (float for ranking), mask, integer weights, exact whole-cell bound:",best)
```
