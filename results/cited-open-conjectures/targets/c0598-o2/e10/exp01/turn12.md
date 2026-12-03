```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

# The unique maximum-degree-eight rooted star surviving the independent
# outside-row two-move test. The star contains the entire neighborhood of r.
g = (3586,453,562,4080,1100,2188,2074,1066,10,13,153,105)
n = len(g)
full = (1 << n)-1
v,x,i,r = range(4)
H = sum(1 << u for u in (2,3,4,5,6,7,8))
assert g[r] == full ^ 15
assert all(((g[a] >> b) & 1) == ((g[b] >> a) & 1)
           for a,b in product(range(n),repeat=2))

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

def append(h,m):
    return tuple(s | ((m>>u&1)<<len(h)) for u,s in enumerate(h))+(m,)

def p6(h):
    def dfs(u, allowed, left):
        nb = h[u] & allowed
        if left == 1:
            return bool(nb)
        return any(dfs(w, allowed & ~h[u], left-1) for w in bits(nb))
    return any(dfs(u, ((1<<len(h))-1) ^ (1<<u), 5) for u in range(len(h)))

assert not p6(g)
P = [s | (1<<u) for u,s in enumerate(g)]
cap = [8-s.bit_count() for s in g]
free = [m for m in range(1,full+1) if not m&(1<<r) and not p6(append(g,m))]
rows = [m for m in free if m.bit_count()<=8 and all(cap[u] for u in bits(m))]
C = list(combinations_with_replacement(range(n),3))
index = {k:a for a,k in enumerate(C)}
start = index[v,x,i]
safe = [full & ~(P[a]|P[b]|P[c]) for a,b,c in C]
occ = [sum(1<<u for u in set(k)) for k in C]
moves = [sorted({index[tuple(sorted(d))] for d in product(*(bits(P[u]) for u in k))})
         for k in C]

def relaxed_game(A):
    # Reaching an outside vertex safely is an immediate robber win.
    # This function even allows all the rows in A to coexist.
    out = []
    for q in occ:
        z = 0
        for m in A:
            if not m&q:
                z |= m
        out.append(z)
    R = safe[:]
    levels = [R]
    while True:
        reply = out[:]
        for k,m in enumerate(R):
            for u in bits(m):
                reply[k] |= P[u]
        F = []
        for k,ds in enumerate(moves):
            m = R[k]
            for d in ds:
                m &= reply[d]
                if not m:
                    break
            F.append(m)
        if not F[start] & (1<<r):
            d = next(d for d in moves[start] if not reply[d] & (1<<r))
            return len(levels),C[d],tuple(bits(P[r]&safe[d]))
        if F == R:
            return 'infinite',None,None
        R = F
        levels.append(R)

print("outside rows, degree-legal rows:",len(free),len(rows))
for name,A in [('individual P6 restriction only',free),('plus individual degree',rows)]:
    print(name, "first impossible horizon, first cop move, first safe replies:",
          relaxed_game(A),flush=True)

# Exact joint feasibility for two safe robber replies. For each possible
# first cop move choose ONE robber response w, then require w to answer
# EVERY second cop move. The selected outside rows must serve all branches.
pool = IDPool()
y = {m:pool.id(('row',m)) for m in rows}
cnf = []
def gate(name,cls):
    gvar = pool.id(('enable',name))
    cnf.extend([[-gvar]+list(c) for c in cls])
    return gvar
def atmost(xs,b):
    if b < 0:
        return [[]]
    return [] if b>=len(xs) else CardEnc.atmost(xs,b,vpool=pool).clauses

degree = gate('cumulative degree',
              [cl for u in range(n) for cl in
               atmost([y[m] for m in rows if m>>u&1],cap[u])])
xs = [y[m] for m in rows if (m&3)==2 and m&H]
ys = [y[m] for m in rows if (m&3)==3]
size = {t:gate(('X',t),atmost(xs,t-4)+atmost(ys,7-t)) for t in range(4,8)}

# Work only with distinct outside neighborhood types: a duplicate cannot
# answer a cop move that its representative cannot answer.
@lru_cache(None)
def demand(d,w):
    return tuple(y[m] for m in rows if (m>>w&1) and not (m&occ[d]))

first = {}
for d in moves[start]:
    choices = []
    for w in bits(P[r]&safe[d]):
        z = pool.id(('choose',d,w))
        choices.append(z)
        req = {demand(e,w) for e in moves[d] if not (P[w]&safe[e])}
        cnf.extend([[-z]+list(t) for t in req])
    first[d] = gate(('first',d),[choices])

@lru_cache(None)
def compatible(s,t):
    h = append(g,s)
    return not p6(append(h,t)) or (max(s.bit_count(),t.bit_count())<8
                                    and not p6(append(h,t | (1<<n))))

pair = pool.id('pair compatibility')
with Solver(name='cadical195',bootstrap_with=cnf) as S:
    def solve(assumptions, with_pairs):
        a = assumptions + ([pair] if with_pairs else [-pair])
        while S.solve(assumptions=a):
            sol = {z for z in S.get_model() if z>0}
            chosen = [m for m in rows if y[m] in sol]
            if not with_pairs:
                return chosen
            bad = [[-pair,-y[s],-y[t]] for s,t in combinations(chosen,2)
                   if not compatible(s,t)]
            if not bad:
                return chosen
            S.append_formula(bad)
        return None

    for name,restr,pairs in [
        ('uncoupled',[],False),('cumulative degree',[degree],False),
        ('pair compatibility',[],True),('degree + pairs',[degree],True)
    ] + [(f'degree + pairs, |X|={t}',[degree,size[t]],True) for t in size]:
        z = solve(restr+list(first.values()),pairs)
        if z is None:
            # Distinguish a universal first move from incompatibility
            # between the responses required for different first moves.
            kills = [d for d in moves[start] if solve(restr+[first[d]],pairs) is None]
            print(name, "UNSAT; individually winning first moves:",[C[d] for d in kills],flush=True)
        else:
            picked = set(z)
            for m in sorted(z):
                if m not in picked:
                    continue
                new = solve(restr+list(first.values())+
                            [-y[t] for t in rows if t not in picked or t==m],pairs)
                if new is not None:
                    picked = set(new)
            print(name,"SAT; minimal row witness:",sorted(picked),
                  "horizon for these rows:",relaxed_game(picked),flush=True)
```
