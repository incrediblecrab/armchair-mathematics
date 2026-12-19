```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from random import Random
from time import monotonic
from pysat.solvers import Solver, NoSuchSolverError

start = monotonic()
end = start + 265
rng = Random(47019)
n, b, t = 47, 19, 8
V = range(n)
FULL = (1 << n) - 1
def edge(u,v):
    return (u,v) if u<v else (v,u)
def bits(z):
    while z:
        h = z & -z
        yield h.bit_length()-1
        z ^= h
rim = {edge(u,(u+1)%n) for u in V}
R = [(1<<((u-1)%n)) | (1<<((u+1)%n)) for u in V]
ch = [e for e in combinations(V,2) if min(e[1]-e[0],n-e[1]+e[0]) not in (1,2,4)]
m = len(ch)
ix = {e:i for i,e in enumerate(ch,1)}
P = [[(p+1)*m + ix[edge((p-i)%n,(p+4*i+1)%n)] for i in range(1,t+1)]
     for p in range(2)]
old = set(P[0]+P[1])
def decode(l):
    return (l-1)//m, (l-1)%m+1
def cross(e,f):
    a,b = e
    c,d = f
    return a<c<b<d or c<a<d<b
X = [0]*(m+1)
try:
    sol = Solver(name='cadical195')
except NoSuchSolverError:
    sol = Solver(name='g4')
add = sol.add_clause
for j,e in enumerate(ch,1):
    p,q = m+j,2*m+j
    for cl in ((-p,j),(-q,j),(-j,p,q),(-p,-q)):
        add(cl)
    for h in range(1,j):
        if cross(e,ch[h-1]):
            X[j] |= 1<<h
            X[h] |= 1<<j
            add([-p,-m-h])
            add([-q,-2*m-h])

def join(A,z):
    a = 0
    for u in bits(z):
        a |= A[u]
    return a

def graph(K):
    A = R.copy()
    for l in K:
        _,j = decode(l)
        u,v = ch[j-1]
        A[u] |= 1<<v
        A[v] |= 1<<u
    return A

def oddg(A):
    for d in range(1,n+1,2):
        if d==1:
            L = list(A)
        else:
            L = [join(A,join(A,z)) for z in L]
        if any(z>>u & 1 for u,z in enumerate(L)):
            return d
    return None

def feasible_union(K):
    # Every chord in any completion of K is present in U. Different
    # chords of U need not be mutually compatible.
    A = graph(K)
    D2 = [join(A,z) for z in A]
    D4 = [join(D2,z) for z in D2]
    blocked = [0,0]
    for l in K:
        p,j = decode(l)
        blocked[p-1] |= X[j]
    available = ((1<<(m+1))-2) & ~(blocked[0]&blocked[1])
    U = A.copy()
    for j in bits(available):
        u,v = ch[j-1]
        if not (D4[u]>>v & 1):
            U[u] |= 1<<v
            U[v] |= 1<<u
    return U

def indep(A,k):
    # Exact clique search in the complement. Each color block in the
    # greedy bound below is a clique of A.
    def rec(S,k):
        if S.bit_count()<k:
            return 0
        if k==1:
            return S & -S
        left = S
        vs, cs = [], []
        c = 0
        while left:
            c += 1
            q = left
            while q:
                h = q & -q
                v = h.bit_length()-1
                vs.append(v)
                cs.append(c)
                left ^= h
                q &= left & A[v]
        for j in range(len(vs)-1,-1,-1):
            if cs[j]<k:
                break
            v = vs[j]
            h = 1<<v
            S ^= h
            z = rec(S & ~A[v],k-1)
            if z:
                return z|h
        return 0
    return rec(FULL,k)

def count_k(A,k):
    @lru_cache(None)
    def f(z,k):
        if not k:
            return 1
        if z.bit_count()<k:
            return 0
        h = z & -z
        return f(z^h,k)+f((z^h)&~A[h.bit_length()-1],k-1)
    val = f(FULL,k)
    f.cache_clear()
    return val

base = graph(old)
assert oddg(base)==7 and indep(base,19) and not indep(base,20)
assert all(not cross(ch[decode(l)[1]-1],ch[decode(h)[1]-1])
           for page in P for l,h in combinations(page,2))
print("A(2,8): alpha=19, odd girth=7, #19-sets =",count_k(base,19),
      "chord choices =",m,flush=True)

E = [[None]*n for _ in V]
D = [[None]*n for _ in V]
top = 3*m
for u,v in combinations(V,2):
    dist = min(v-u,n-v+u)
    E[u][v] = E[v][u] = 0 if dist==1 else ix.get((u,v))
    if dist==2:
        D[u][v] = D[v][u] = 0
    elif dist not in (1,3):
        top += 1
        D[u][v] = D[v][u] = top
def forbid(*xs):
    if None not in xs:
        add([-x for x in xs if x])
for u,v in combinations(V,2):
    forbid(E[u][v],D[u][v])
    for w in V:
        if w==u or w==v:
            continue
        x,y,z = E[u][w],E[v][w],D[u][v]
        if x is not None and y is not None and z!=0:
            add(([-x] if x else [])+([-y] if y else [])+([z] if z else []))
        forbid(E[u][v],D[u][w],D[v][w])
for j in range(1,m+1):
    A = graph([m+j])
    D2 = [join(A,z) for z in A]
    for u in V:
        for v in bits(join(D2,D2[u]) & ~((1<<(u+1))-1)):
            h = ix.get((u,v),0)
            if h>j:
                add([-j,-h])

maps = [[(a+s*u)%n for u in V] for a in V for s in (1,-1)]
emap = [[0]+[ix[edge(g[u],g[v])] for u,v in ch] for g in maps]
jobs = [tuple(a+c) for a in combinations(P[0],4) for c in combinations(P[1],4)]
rng.shuffle(jobs)
JALL = (1<<len(jobs))-1
membership = {l:sum(1<<j for j,K in enumerate(jobs) if l in K) for l in old}
covered = 0
cores = set()
loaded = set()
stats = Counter()

def learn_core(K):
    global covered
    K = [decode(l) for l in K]
    for g in emap:
        for flip in (False,True):
            T = tuple(sorted((3-p if flip else p)*m+g[j] for p,j in K))
            if T in cores:
                continue
            cores.add(T)
            add([-l for l in T])
            if all(l in old for l in T):
                z = JALL
                for l in T:
                    z &= membership[l]
                covered |= z

def hit_clause(I):
    return [ix[e] for e in combinations(bits(I),2) if e in ix]
def load(I):
    if I in loaded:
        return
    vs = tuple(bits(I))
    assert len(vs)==b and all(edge(u,(u+1)%n) not in set(combinations(vs,2)) for u in vs)
    orbit = {sum(1<<g[v] for v in vs) for g in maps} if len(loaded)<26000 else {I}
    for J in orbit-loaded:
        add(hit_clause(J))
    loaded.update(orbit)
for c in V:
    I = sum(1<<j for j in V if (c-b*j)%n<b)
    assert all(not (base[u]&I) for u in bits(I))
    load(I)
assert len(loaded)==n

def core_from_witness(K,I):
    K = list(K)
    for l in tuple(K):
        T = [h for h in K if h!=l]
        U = feasible_union(T)
        if all(not (U[u]&I) for u in bits(I)):
            K = T
    load(I)
    learn_core(K)

# First test every minimal retention pattern against its union relaxation.
for j,K in enumerate(jobs):
    if covered>>j & 1:
        continue
    U = feasible_union(K)
    I = indep(U,b)
    stats["union tests"] += 1
    if I:
        stats["union cores"] += 1
        core_from_witness(K,I)
    if monotonic()>start+55:
        break
print("union relaxation:",covered.bit_count(),"/ 4900 excluded;",
      dict(stats),"seconds",round(monotonic()-start,1),flush=True)

candidate = None
def check(K,until,global_mode=False):
    global candidate
    while monotonic()<until:
        sol.conf_budget(1400)
        res = sol.solve_limited(assumptions=list(K))
        if res is None:
            continue
        if not res:
            if not global_mode:
                learn_core(sol.get_core() or [])
            return "UNSAT"
        pos = set(x for x in sol.get_model() if x>0)
        M = tuple(l for l in range(m+1,3*m+1) if l in pos)
        A = graph(M)
        I = indep(A,b)
        stats["SAT models"] += 1
        if not I:
            pages = [[ch[decode(l)[1]-1] for l in M if decode(l)[0]==p] for p in (1,2)]
            assert all(not cross(e,f) for page in pages for e,f in combinations(page,2))
            assert all(len(set(M)&set(page))>=4 for page in P)
            og = oddg(A)
            assert og is not None and og>=7
            alpha = next(k for k in range(b-1,0,-1) if indep(A,k))
            assert count_k(A,b)==0 and count_k(A,alpha)>0 and 2*n>5*alpha
            candidate = (pages,og,alpha)
            return "candidate"
        assert I not in loaded
        load(I)
        T = tuple(l for l in M if l in old) if global_mode else tuple(K)
        U = feasible_union(T)
        H = [A[u]|U[u] for u in V]
        J = indep(H,b)
        if J:
            core_from_witness(T,J)
            stats["model retention cores"] += 1
            if not global_mode:
                return "UNSAT"
            continue
        F = feasible_union(M)
        J = indep(F,b)
        if J:
            load(J)
        # Find surviving sets with few possible hitting chords under T.
        for density in (.45,.18,.065):
            B = A.copy()
            for u in V:
                for v in bits((U[u] & ~A[u]) >> (u+1)):
                    v += u+1
                    if rng.random()<density:
                        B[u] |= 1<<v
                        B[v] |= 1<<u
            J = indep(B,b)
            if J:
                load(J)
                choices = [j for j in hit_clause(J)
                           if U[ch[j-1][0]] >> ch[j-1][1] & 1]
                add([-l for l in T]+choices)
                break
    return "pending"

# Start locally, so an UNSAT assumption core can exclude translated jobs.
for r,quota in ((8,1),(7,10),(6,15),(5,30),(4,10000)):
    if candidate or covered==JALL or monotonic()>=start+125:
        break
    if r==4:
        tasks = ((j,jobs[j]) for j in range(len(jobs)))
    else:
        allr = list(combinations(P[0],r))
        allq = list(combinations(P[1],r))
        tasks = [(None,tuple(rng.choice(allr)+rng.choice(allq))) for _ in range(quota)]
    num = 0
    for j,K in tasks:
        if candidate or covered==JALL or monotonic()>=start+125:
            break
        if j is not None and (covered>>j)&1:
            continue
        if any(set(C)<=set(K) for C in cores if all(l in old for l in C)):
            continue
        check(K,min(start+125,monotonic()+2))
        num += 1
    print("local",r,"+",r,"tested",num,"coverage",covered.bit_count(),
          "cuts",len(loaded),"models",stats["SAT models"],
          "seconds",round(monotonic()-start,1),flush=True)

status = "UNSAT by cores" if covered==JALL else "pending"
if not candidate and covered!=JALL:
    # At least four true out of eight, on each prescribed original page.
    for page in P:
        for clause in combinations(page,5):
            add(clause)
    # From here onwards no assumption core using these unguarded clauses
    # is transported. Only the separately proved geometric cores are.
    status = check((),end,True)
print("FINAL prescribed-page retention:",status,"candidate",candidate,
      "covered by local cores",covered.bit_count(),"of",len(jobs),
      "cuts",len(loaded),"stats",dict(stats),
      "seconds",round(monotonic()-start,1),flush=True)
sol.delete()
```
