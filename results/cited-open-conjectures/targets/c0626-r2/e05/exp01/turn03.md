```python
import itertools as it
import math
import time
from collections import defaultdict, Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

sites = [(0,0,0),(1,0,0),(0,1,0),(1,1,0),(2,0,0),(0,2,0),
         (0,0,1),(1,0,1),(0,1,1),(1,1,1)]

def spectrum(m):
    R = [0]*(sum(m)+1)
    for u in it.product(*(range(v+1) for v in m)):
        x = 0
        for t,n in enumerate(u):
            if n&1: x ^= t
        R[sum(u)] |= 1<<x
    return R

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def minimal(seq):
    out = []
    for a in sorted(set(seq),key=lambda a:(a.bit_count(),a)):
        if not any((a&b)==b for b in out):
            out.append(a)
    return out

dom = [dict() for _ in range(10)]
for m in it.product(range(8),repeat=4):
    c = sum(m)
    if c>9: continue  # previous exact single-site enumeration
    R = spectrum(m)
    if c>=8 and R[8]&1: continue
    f = sum(R[2*r]<<(4*(r-1)) for r in range(1,c//2+1))
    dom[c].setdefault(f,m)

pool = IDPool()
s = Solver(name='cadical195')
C = [[0]+[pool.id(('cap',i,c)) for c in range(1,10)] for i in range(10)]
E = [[pool.id(('even',i,b)) for b in range(16)] for i in range(10)]
for i in range(10):
    for c in range(2,10):
        s.add_clause([-C[i][c],C[i][c-1]])
for c,D in enumerate(dom):
    H = [0]
    for f in minimal(D):
        H = minimal(q for p in H for q in
                    ([p] if p&f else [p|1<<j for j in bits(f)]))
    for i in range(10):
        for clause in H:
            s.add_clause([-C[i][c]]+[E[i][j] for j in bits(clause)])
    print("capacity/minimal oriented even spectra/prime constraints:",c,len(minimal(D)),len(H))
s.add_clause([C[4][1]])
s.add_clause([C[5][1]])
for c in range(1,10):
    s.add_clause([-C[4][c],C[5][c]])  # swap x,y to order the extras
s.append_formula(CardEnc.equals([v for row in C for v in row[1:]],bound=47,
                                vpool=pool,encoding=EncType.totalizer).clauses)

# Compile the even-site witness cuts into a shared plane DP.
# A state is (half-length, x mod 4, y mod 4); its four literals
# refer to attainable *undivided* XOR tags. Backward filtering is
# projection-only and merely removes states useless to both target lengths.
def step(k,i,r):
    h,x,y = k
    a,b,_ = sites[i]
    return (h+r,(x+r*a)%4,(y+r*b)%4)

def layers(order):
    A = [{(0,0,0)}]
    for i in order:
        A.append({step(k,i,r) for k in A[-1] for r in range(5) if k[0]+r<=12})
    return A

bot = [4,1,0,5,2,3]
top = [6,7,8,9]
A,B = layers(bot),layers(top)
matches = [(k,(L-k[0],(-k[1])%4,(-k[2])%4))
           for L in (4,12) for k in A[-1] if k[0]%4==0
           and (L-k[0],(-k[1])%4,(-k[2])%4) in B[-1]]
TRUE = pool.id('true')
s.add_clause([TRUE])

def compile_plane(order,A,ends):
    good = [None]*(len(order)+1)
    good[-1] = set(ends)
    for j in reversed(range(len(order))):
        good[j] = {k for k in A[j] if any(step(k,order[j],r) in good[j+1]
                                           for r in range(5))}
    D = {(0,0,0):{0:TRUE}}
    for j,i in enumerate(order):
        nxt = {k:{t:pool.id(('dp',i,k,t)) for t in (range(4) if k[0] else [0])}
               for k in good[j+1]}
        for k,states in D.items():
            for r in range(5):
                dest = nxt.get(step(k,i,r))
                if dest is None: continue
                for t,v in states.items():
                    if r==0:
                        s.add_clause([-v,dest[t]])
                    else:
                        for x in range(4):
                            s.add_clause([-v,-E[i][4*(r-1)+x],dest[t^x]])
        D = nxt
    return D

P = compile_plane(bot,A,(u for u,v in matches))
Q = compile_plane(top,B,(v for u,v in matches))
for u,v in matches:
    for t in P[u].keys() & Q[v].keys():
        s.add_clause([-P[u][t],-Q[v][t]])
print("plane matches:",len(matches),"SAT variables/clauses:",s.nof_vars(),s.nof_clauses(),flush=True)

# Exact cross-check independent of the constraint encoding.
def indexed(ms):
    dp = np.zeros((25,8,8,8,4),dtype=np.int64)
    dp[0,0,0,0,0] = 1
    for xyz,m in zip(sites,ms):
        for t,n in enumerate(m):
            for _ in range(n):
                dp[1:] += np.roll(dp[:-1],xyz,axis=(1,2,3))[...,np.arange(4)^t]
    assert int(dp[24].sum())==math.comb(47,24)
    return int(dp[8,0,0,0,0]),int(dp[24,0,0,0,0])

def direct_even(ms):
    D = {(0,0,0,0,0)}
    for (x,y,z),m in zip(sites,ms):
        R = spectrum(m)
        D = {(h+r,(a+r*x)%4,(b+r*y)%4,(d+r*z)%4,t^u)
             for h,a,b,d,t in D for r in range(sum(m)//2+1)
             if h+r<=12 for u in bits(R[2*r])}
    return tuple((h,0,0,0,0) in D for h in (4,12))

start = time.monotonic()
excluded = []
unknown = []
def attempt(ass,budget):
    s.conf_budget(budget)
    return s.solve_limited(assumptions=ass)

ans = attempt([],30000)
print("root even-avoidance SAT:",ans,"seconds:",round(time.monotonic()-start,1),flush=True)
if ans is None:
    for a,b in it.combinations_with_replacement(range(1,10),2):
        if time.monotonic()-start>160: break
        ass = [C[4][a],C[5][b]]
        if a<9: ass.append(-C[4][a+1])
        if b<9: ass.append(-C[5][b+1])
        v = attempt(ass,7000)
        if v is True:
            ans = True
            break
        (excluded if v is False else unknown).append((a,b))
    print("UNSAT ordered extra capacities:",excluded,"budget-limited:",unknown,flush=True)
if ans is True:
    model = set(s.get_model())
    caps = [sum(v in model for v in row[1:]) for row in C]
    ms = []
    for c,row in zip(caps,E):
        f = sum(1<<j for j,v in enumerate(row) if v in model)
        m = next(dom[c][g] for g in minimal(dom[c]) if (f&g)==g)
        ms.append(m)
    assert sum(caps)==47 and 0<caps[4]<=caps[5]
    ev = direct_even(ms)
    assert ev==(False,False)
    print("exact even-avoidance model capacities:",caps,"tags:",ms,flush=True)
    print("direct even 8/24 feasibility:",ev,"full indexed N8/N24:",indexed(ms),flush=True)
elif ans is False or len(excluded)==45:
    print("EXHAUSTED: the two-extra support always admits an even-site 8- or 24-sum.")
```

