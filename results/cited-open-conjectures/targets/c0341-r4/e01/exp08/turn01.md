```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Split each site of P6 x C_N into L=0 and R=1, joined by an edge.
# East uses R, west uses L, north uses bit r of the column, south its complement.
# These splits respect the cyclic order of the four ports, so preserve planarity.
start = time.monotonic()
def bit(a, r):
    return (a >> r) & 1

def lengths(a, b):
    return tuple(6 + bit(b,r)-bit(b,r+1)-bit(a,r)+bit(a,r+1)
                 for r in range(5))

length = {(a,b): lengths(a,b) for a,b in product(range(64), repeat=2)}
succ = {a: [b for b in range(64) if 5 not in length[a,b]] for a in range(64)}
rev = [int(f'{a:06b}'[::-1], 2) for a in range(64)]
def canon(t):
    variants = []
    for q in (t, tuple(63-rev[a] for a in t)):
        for s in (q, tuple(63-a for a in reversed(q))):
            variants.extend(s[i:]+s[:i] for i in range(len(s)))
    return min(variants)

def enumerate_period(p):
    reps, labeled = set(), 0
    def visit(t):
        nonlocal labeled
        if len(t) == p:
            if t[0] not in succ[t[-1]]:
                return
            ls = {x for i,a in enumerate(t) for x in length[a,t[(i+1)%p]]}
            if {4,7} <= ls:
                labeled += 1
                if t[0] == min(t):
                    reps.add(canon(t))
            return
        for b in succ[t[-1]]:
            visit(t+(b,))
    for a in range(64):
        visit((a,))
    return labeled, sorted(reps)

def graph(t):
    n = len(t)
    def v(j,r,h):
        return 12*(j%n)+2*r+h
    edges, seven = [], None
    for j,a in enumerate(t):
        b = t[(j+1)%n]
        for r in range(6):
            edges.extend([(v(j,r,0),v(j,r,1)), (v(j,r,1),v(j+1,r,0))])
            if r < 5:
                edges.append((v(j,r,bit(a,r)),v(j,r+1,1-bit(a,r+1))))
                if length[a,b][r] == 7 and seven is None:
                    face = []
                    for col,row,h,k in ((j,r,bit(a,r),1),(j+1,r,0,bit(b,r)),
                                        (j+1,r+1,1-bit(b,r+1),0),
                                        (j,r+1,1,1-bit(a,r+1))):
                        face.append(v(col,row,h))
                        if h != k:
                            face.append(v(col,row,k))
                    seven = tuple(face)
    E = set(tuple(sorted(e)) for e in edges)
    assert len(E) == len(edges) and len(set(seven)) == 7
    assert all(tuple(sorted((seven[i-1],seven[i]))) in E for i in range(7))
    return edges, seven

def color(t, target):
    E, seven = graph(t)
    n = 12*len(t)
    q = 7 if target == 'C7' else 5
    def x(v,c):
        return 1+q*v+c
    clauses = []
    if target == 'C7':
        for v in range(n):
            clauses.append([x(v,c) for c in range(q)])
            clauses.extend([-x(v,c),-x(v,d)] for c,d in combinations(range(q),2))
        for u,v in E:
            clauses.extend([-x(u,c),x(v,(c-1)%q),x(v,(c+1)%q)] for c in range(q))
        clauses.extend([x(v,c)] for c,v in enumerate(seven))
    else:
        for v in range(n):
            clauses.extend([x(v,c) for c in range(q) if c != omitted]
                           for omitted in range(q))
        for u,v in E:
            clauses.extend([-x(u,c),-x(v,c)] for c in range(q))
        u,v = E[0]
        clauses.extend([x(u,0)],) if False else None
        clauses += [[x(u,0)],[x(u,1)],[x(v,2)],[x(v,3)]]
    with Solver(name='g3', bootstrap_with=clauses) as s:
        s.conf_budget(30000)
        ans = s.solve_limited()
        if ans is not True:
            return ans, None
        M = set(s.get_model())
    sets = [tuple(c for c in range(q) if x(v,c) in M) for v in range(n)]
    if target == 'C7':
        f = tuple(S[0] for S in sets)
        assert all((f[u]-f[v])%7 in (1,6) for u,v in E)
        return True, ''.join(map(str,f))
    f = [sum(1<<c for c in S[:2]) for S in sets]
    assert all(a.bit_count()==2 for a in f) and all(f[u]&f[v]==0 for u,v in E)
    return True, '.'.join(map(str,f))

@lru_cache(None)
def configs(a):
    choices = []
    for z in product((-1,0,1), repeat=6):
        if any(z[r]==bit(a,r) and z[r+1]==1-bit(a,r+1) for r in range(5)):
            continue
        L,R = (sum((h==b)<<r for r,h in enumerate(z)) for b in (0,1))
        choices.append((L,R,[2*r+h for r,h in enumerate(z) if h>=0]))
    return choices

def transfer(a,w):
    B = np.full((64,64), -10**8, dtype=np.int64)
    for L,R,V in configs(a):
        B[L,R] = sum(w[v] for v in V)
    for k in range(6):
        ix = np.array([s for s in range(64) if s & (1<<k)])
        B[ix] = np.maximum(B[ix], B[ix^(1<<k)])
    return B[np.arange(63,-1,-1)]

def mul(X,Y):
    return np.max(X[:,:,None]+Y[None,:,:], axis=1)

def alpha(t,m,w):
    P = transfer(t[0],w[:12])
    for j in range(1,len(t)):
        P = mul(P,transfer(t[j],w[12*j:12*j+12]))
    Q = P
    for _ in range(m-1):
        Q = mul(Q,P)
    return int(Q.diagonal().max())

for p in (1,2,3,4):
    labeled, reps = enumerate_period(p)
    print("period",p,"eligible labeled",labeled,"symmetry classes",len(reps),flush=True)
    if not reps:
        continue
    # Test small cyclic quotients first: every certificate pulls back for every m.
    test = reps if p==3 else reps[::max(1,(len(reps)+127)//128)]
    counts, examples = Counter(), {}
    for t in test:
        if time.monotonic()-start > 235:
            break
        ok, cert = color(t,'C7')
        key = 'C7'
        if ok is not True:
            ok2, cert = color(t,'5:2')
            key = ('noC7' if ok is False else 'unknownC7') + '/5:2=' + str(ok2)
        counts[key] += 1
        if key not in examples:
            m = (7+p-1)//p
            W = [1]*(12*p)
            A = alpha(t,m,W)
            E,F = graph(t)
            H = [int(v in F) for v in range(12*p)]
            AH = alpha(t,m,H)
            examples[key] = (t,m,A,AH,cert)
    print("quotient tests",dict(counts),"examples (template,m,uniform A,heptagon-orbit A,quotient coloring)",examples,flush=True)
```
