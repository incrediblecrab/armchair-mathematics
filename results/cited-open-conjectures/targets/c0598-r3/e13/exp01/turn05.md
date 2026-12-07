```python
import itertools as I
import time
from collections import Counter
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def attach(a, m):
    return tuple(x | ((m >> j & 1) << len(a)) for j,x in enumerate(a)) + (m,)

def p6(a):
    F = (1 << len(a))-1
    def path(v, free, n):
        choices = a[v] & free
        if n == 5:
            return bool(choices)
        return any(path(j, free & ~a[v], n+1) for j in bits(choices))
    return any(path(j, F ^ (1 << j), 1) for j in range(len(a)))

def closed(a):
    return [x | 1 << j for j,x in enumerate(a)]

def dilations(N, Q):
    D = [0] * (1 << Q.bit_length())
    for i in range(1,len(D)):
        b = i & -i
        D[i] = D[i-b] | (N[b.bit_length()-1] & Q)
    return D

def parked(a,Q):
    N = closed(a)
    D = dilations(N,Q)
    T = [Q & ~m for m in N]
    while all(T):
        U = T.copy()
        for c in range(len(a)):
            for j in bits(N[c]):
                U[c] &= D[T[j]]
        if U == T:
            return True
        T = U
    return False

def two_win(a,Q):
    q = list(bits(Q))
    N = closed(a)
    D = dilations(N,Q)
    T = {(x,y): Q & ~(N[x]|N[y]) for x,y in I.product(q,repeat=2)}
    while all(T.values()):
        U = T.copy()
        for (x,y) in U:
            for j,k in I.product(bits(N[x]&Q),bits(N[y]&Q)):
                U[x,y] &= D[T[j,k]]
        if U==T:
            return False
        T=U
    return True

def rup(cnf):
    with Glucose4(bootstrap_with=cnf,with_proof=True) as s:
        if s.solve():
            return None
        proof = s.get_proof() or []
    count = 0
    with Minisat22(bootstrap_with=cnf) as check:
        for line in proof + ['0']:
            if line.startswith('d'):
                continue
            ls = list(map(int,line.split()))
            assert ls.pop()==0
            ok,_ = check.propagate(assumptions=[-l for l in ls])
            assert not ok, ('not RUP',count,ls)
            count += 1
            if not ls:
                return count
            check.add_clause(ls)

def audit(G,a,Q):
    w = len(a)
    q = list(bits(Q))
    h,u = w,w+1
    A = attach(attach(a,0),0)
    def ok(b):
        return not p6(b) and parked(b,Q)
    M = [m for m in range(1<<w) if m&Q and ok(attach(A,(1<<h)|m))]
    # L gives the possible adjacencies of two distinct private row vertices.
    autos = nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()
    perms = [{m:sum(1<<f[t] for t in bits(m)) for m in M} for f in autos]
    L = {}
    for i,x in enumerate(M):
        a1 = attach(A,x|(1<<h))
        for y in M[i:]:
            if (0,x,y) in L:
                continue
            orb = {(f[x],f[y]) for f in perms}
            for same in (0,1):
                m = y | (1 << (h if same else u))
                opt = sum(1<<e for e in (0,1) if ok(attach(a1,m|(e<<len(a1)))))
                for X,Y in orb:
                    L[same,X,Y] = L[same,Y,X] = opt

    pool = IDPool()
    v = pool.id
    cnf = []
    P = {(s,x):v(('present',s,x)) for s,x in I.product((0,1),M)}
    for s,cap in enumerate((9,13-w)):
        ls = [P[s,x] for x in M]
        cnf.append(ls)
        if len(ls)>cap:
            cnf.extend(CardEnc.atmost(ls,cap,vpool=pool).clauses)
        for x,y in I.combinations(M,2):
            if not L[1,x,y]:
                cnf.append([-P[s,x],-P[s,y]])
    for x,y in I.product(M,repeat=2):
        if not L[0,x,y]:
            cnf.append([-P[0,x],-P[1,y]])
    for j in range(w):
        ls = [p for (s,m),p in P.items() if m>>j&1]
        cap = 9-a[j].bit_count()
        if len(ls)>cap:
            cnf.extend(CardEnc.atmost(ls,cap,vpool=pool).clauses)

    # Concrete vertex names for arbitrary fixed representatives of row types.
    guards = (h,u)
    rows = {(s,m):w+2+i for i,(s,m) in enumerate(P)}
    inv = {y:k for k,y in rows.items()}
    N = closed(a)
    def pos(*vs):
        return tuple(sorted(vs))
    root = {pos(h,u,z) for z in q} | {pos(h,u,y) for y in inv}
    states = set(root)
    for s in (0,1):
        hold = guards[1-s]
        states.update(pos(hold,x,z) for x,z in I.combinations_with_replacement(q,2))
        states.update(pos(hold,rows[s,m],z) for m,z in I.product(M,q))

    # Mandatory cop moves only. Distinct rows are never assumed adjacent.
    def step(x,y):
        if x==y: return True
        if x>y: x,y=y,x
        if y<w: return bool(a[x]>>y&1)
        if y not in inv: return False
        side,m = inv[y]
        return bool(m>>x&1) if x<w else x==guards[side]

    internal, esc, require = {}, {}, {}
    for C in states:
        cover = 0
        row = None
        for z in C:
            if z<w: cover |= N[z]
            if z in inv:
                row = inv[z]
                cover |= row[1]
        internal[C] = Q & ~cover
        require[C] = P[row] if row is not None else 0
        missing = [s for s,g in enumerate(guards) if g not in C]
        esc[C] = []
        if missing:
            s, = missing
            for y in M:
                if any(z<w and y>>z&1 for z in C): continue
                if row is not None and not (L[1,row[1],y]&1): continue
                esc[C].append((y,P[s,y]))

    S = {(C,r):v(('S',C,r)) for C in states for r in bits(internal[C])}
    R = {(C,r):v(('reply',C,r)) for C in states for r in q}
    for C in states:
        if C in root:
            cnf.append(([-require[C]] if require[C] else []) +
                       [S[C,r] for r in bits(internal[C])])
        for r in q:
            cnf.append([-R[C,r]]+[S[C,t] for t in bits(internal[C]&N[r])] +
                       [p for y,p in esc[C] if y>>r&1])

    # Generate legal matchings between triples independently of the move
    # rules used in turn 4. Index destination triples by two occupied vertices.
    by2 = {}
    for C in states:
        for j,k in set(I.combinations(C,2)):
            by2.setdefault((j,k),set()).add(C)
    verts = set(I.chain.from_iterable(states))
    nb = {x:{y for y in verts if step(x,y)} for x in verts}
    for C in states:
        if not internal[C]: continue
        x,y,z = sorted(C,key=lambda j:len(nb[j]))
        reach = set()
        for j,k in I.product(nb[x],nb[y]):
            for E in by2.get(tuple(sorted((j,k))),()):
                a0,b0,c0 = E
                t = a0+b0+c0-j-k
                if t in nb[z]:
                    reach.add(E)
        for E in reach:
            gate = [-require[E]] if require[E] and require[E]!=require[C] else []
            cnf.extend([[-S[C,r],R[E,r]]+gate for r in bits(internal[C])])
    nproof = rup(cnf)
    return len(M),len(cnf),nproof

atlas = nx.graph_atlas_g()
t0 = time.monotonic()
stats = Counter()
for d in (9,8,7):
    for i,G in enumerate(atlas):
        if len(G)!=13-d: continue
        a = tuple(sum(1<<v for v in G[j]) for j in range(len(G)))
        if p6(a): continue
        comps = [sum(1<<v for v in c) for c in nx.connected_components(G)]
        cs = [Q for Q in comps if Q.bit_count()>=4 and parked(a,Q)]
        if not cs: continue
        Q, = cs
        assert two_win(a,Q)
        if time.monotonic()-t0>251:
            print('resume at',i,'subtotal',dict(stats),flush=True)
            raise SystemExit
        m,n,p = audit(G,a,Q)
        print(d,i,'types',m,'clauses',n,'RUP additions incl empty',p,flush=True)
        if p is None: raise RuntimeError('independent relaxation survived')
        stats[d,'UNSAT']+=1
        stats[d,'RUP']+=p
print('TOTAL',dict(stats))
```
