```python
import time
from itertools import combinations
from fractions import Fraction
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Repeat the joint search, excluding a known safe region: a partition into
# r-2 independent sets and a triangle-free block. No clique or core is fixed.
# To escape the time-limited global edge solves, optimize whole incident
# edge rows using integer branch-and-cut, retaining a partition obstruction.
end = time.monotonic() + 235
N, Q = 960, 1 << 17
stats, best, upper, seen = Counter(), {}, {}, set()

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def cliques(G, s, h):
    if h == 1:
        for j in bits(s):
            yield 1 << j
        return
    while s.bit_count() >= h:
        b = s & -s
        s ^= b
        for C in cliques(G, s & G[b.bit_length()-1], h-1):
            yield b | C

def initial(k,r,rng):
    G = [0]*k
    pairs = list(combinations(range(k),2))
    for ix in rng.permutation(len(pairs)):
        a,b = pairs[ix]
        if next(cliques(G,G[a]&G[b],r-1),0) == 0:
            G[a] |= 1 << b
            G[b] |= 1 << a
    return G

def partition_solver(G,r,i=-1):
    k, t = len(G), r-1
    v = lambda a,c: 1+t*a+c
    x = lambda a: 1+t*k+a
    full = (1<<k)-1
    rest = full if i<0 else full ^ (1<<i)
    cs = []
    for a in range(k):
        cs.append([v(a,c) for c in range(t)])
        cs.extend([-v(a,c),-v(a,d)] for c,d in combinations(range(t),2))
    for edge in cliques(G,rest,2):
        a,b = bits(edge)
        cs.extend([-v(a,c),-v(b,c)] for c in range(t-1))
        if i >= 0:
            cs.append([-x(a),-x(b),-v(i,t-1),-v(a,t-1),-v(b,t-1)])
    for C in cliques(G,rest,3):
        cs.append([-v(a,t-1) for a in bits(C)])
    if i >= 0:
        for a in bits(rest):
            cs.extend([-x(a),-v(i,c),-v(a,c)] for c in range(t-1))
    return Solver(name="g3",bootstrap_with=cs)

def hard(G,r):
    with partition_solver(G,r) as s:
        return not s.solve()

def edge_row(G,r,i,c,group):
    k = len(G)
    rest = ((1<<k)-1) ^ (1<<i)
    old = bx = G[i]
    val = sum(c[j] for j in bits(bx))
    pos = sum(1<<j for j in bits(rest) if c[j]>0)
    if sum(c[j] for j in bits(pos)) <= val:
        stats[group,"exact_rows"] += 1
        return
    forbidden = list(cliques(G,rest,r))
    required = []
    sat = None
    nodes = 0
    truncated = False

    def visit(lo,hi,ub):
        nonlocal val,bx,nodes,truncated,sat
        if ub <= val:
            return
        if nodes >= 360:
            truncated = True
            return
        nodes += 1
        x = lo | (hi & pos)
        C = next((C for C in forbidden if C & x == C),0)
        if C:
            # At least one edge from i to this r-clique must be absent.
            prev = 0
            for j in sorted(bits(C & ~lo),key=lambda j:c[j]):
                b = 1<<j
                visit(lo|prev,hi^b,ub-c[j])
                prev |= b
            return
        P = next((P for P in required if not P & x),None)
        if P is None and (x & old) != old:
            if sat is None:
                sat = partition_solver(G,r,i)
            t = r-1
            if sat.solve(assumptions=[(1+t*k+j)*(1 if x>>j&1 else -1)
                                      for j in bits(rest)]):
                model = sat.get_model()
                col = [next(c for c in range(t) if model[t*j+c]>0) for j in range(k)]
                same = sum(1<<j for j in bits(rest) if col[j]==col[i])
                if col[i] < t-1:
                    P = same
                else:
                    # In the triangle-free block the neighbors of i must
                    # stay independent. Complete them to a maximal such set.
                    independent = same & x
                    for j in bits(same & ~x):
                        if not G[j] & independent:
                            independent |= 1<<j
                    P = same & ~independent
                assert not P & x and P & old
                required.append(P)
        if P is None:
            val,bx = ub,x
            return
        prev = 0
        for j in sorted(bits(P & hi),key=lambda j:-c[j]):
            b = 1<<j
            visit(lo|b,hi & ~prev,ub+c[j])
            prev |= b

    visit(0,rest,sum(c[j] for j in bits(pos)))
    if sat is not None:
        sat.delete()
    stats[group,"limited_rows" if truncated else "exact_rows"] += 1
    if bx != old:
        stats[group,"changed_rows"] += 1
        for j in bits(bx^old):
            G[j] ^= 1<<i
        G[i] = bx

def adjacency(G):
    return np.array([[(row>>j)&1 for j in range(len(G))] for row in G],dtype=np.int64)

def gram(A,w):
    d = np.sqrt(w/N)
    z,V = np.linalg.eigh(A*np.outer(d,d))
    def factor(sign):
        u = sign*z>0
        L = np.rint(Q*V[:,u]*np.sqrt(sign*z[u])/d[:,None]).astype(np.int64)
        return L, (L@L.T).astype(object)
    L,T = factor(1)
    return L,T,factor(-1)[1]

def record(G,w,group):
    key = (tuple(G),tuple(map(int,w)))
    A = adjacency(G)
    L,T,U = gram(A,w)
    if key in seen:
        return T
    seen.add(key)
    budget,k = group
    full = (1<<k)-1
    assert next(cliques(G,full,budget+1),0)==0 and hard(G,budget)
    r = next(h for h in range(budget,1,-1) if next(cliques(G,full,h),0))
    W = np.outer(w,w).astype(object)
    den = N*N*Q**4*(r-1)**2
    low = Fraction(r*r*int(np.sum(W*T*(2*Q**2*A-T))),den)
    high = Fraction(r*r*int(np.sum(W*(Q**2*A+U)**2)),den)
    assert low <= high
    mask = sum(((G[i]>>j)&1)<<e for e,(i,j) in enumerate(combinations(range(k),2)))
    upper[group] = max(upper.get(group,Fraction(0)),high)
    if group not in best or low > best[group][0]:
        best[group] = (low,high,r,hex(mask),w.tolist())
    stats[group,"certified_below"] += high < 1
    stats[group,"objects"] += 1
    if high >= 1:
        print("CHECK",group,r,hex(mask),w.tolist(),low,high,flush=True)
        if low > 1:
            print("EXACT CROSSING, L numerator with denominator",Q,L.tolist(),flush=True)
            raise SystemExit
    return T

def transfer(A,w,T,floor,rng):
    H = T*(2*Q**2*A-T)
    g = H@w
    pairs = list(combinations(range(len(w)),2))
    for _ in range(10):
        changed = False
        for ix in rng.permutation(len(pairs)):
            i,j = pairs[ix]
            left,right = floor-int(w[i]),int(w[j])-floor
            a,b = int(H[i,i]+H[j,j]-2*H[i,j]),int(g[i]-g[j])
            ts = [0,left,right]
            if a<0:
                t = b//(-a)
                ts.extend(max(left,min(right,v)) for v in (t,t+1))
            t = max(ts,key=lambda t:t*(2*b+a*t))
            if t:
                w[i] += t
                w[j] -= t
                g += t*(H[:,i]-H[:,j])
                changed = True
        if not changed:
            break

for r,h in [(3,"1f59f733b34bdac5cd2a9aa762fd8b3b170dffe6fff1d75c"),
            (4,"3bfb5f72cac9bffaf6ffdfdefecdfef7f677f65ebdfefec9")]:
    G = [0]*20
    for e,(i,j) in enumerate(combinations(range(20),2)):
        if int(h,16)>>e&1:
            G[i] |= 1<<j
            G[j] |= 1<<i
    print("previous closest, budget",r,"survives partition screen:",hard(G,r),flush=True)

for rep in range(20):
    for k in (12,20,16,24,10):
        for r in (3,4):
            if time.monotonic() >= end:
                break
            group = r,k
            rng = np.random.default_rng(20261203+10000*rep+100*k+r)
            for _ in range(150):
                G = initial(k,r,rng)
                stats[group,"random_templates"] += 1
                if hard(G,r):
                    break
            else:
                continue
            stats[group,"hard_starts"] += 1
            f = N//(2*k)
            w = f + rng.multinomial(N-k*f,rng.dirichlet(np.full(k,2.0)))
            T = record(G,w,group)
            for floor in (f,max(1,f//3),1,1):
                if time.monotonic() >= end:
                    break
                for i in rng.permutation(k):
                    i = int(i)
                    c = [int(w[j])*int(T[i,j]) for j in range(k)]
                    edge_row(G,r,i,c,group)
                T = record(G,w,group)
                transfer(adjacency(G),w,T,floor,rng)
                assert w.min()>=floor and w.sum()==N
                T = record(G,w,group)
        if time.monotonic() >= end:
            break
    if time.monotonic() >= end:
        break

for group in sorted({g for g,_ in stats}):
    print(group,{s:v for (g,s),v in stats.items() if g==group})
    if group in best:
        lo,hi,*_ = best[group]
        print(" exact enclosure for maximum R, units 1e-9:",
              (lo*10**9).__floor__(),(upper[group]*10**9).__ceil__())
for r in (3,4):
    winners = [v for (b,k),v in best.items() if b==r]
    if winners:
        lo,hi,actual,mask,w = max(winners,key=lambda v:v[0])
        print("best hard object",r,"actual omega",actual,"lex edge mask",mask,
              "weights",w,"R interval",str(lo),str(hi))
```
