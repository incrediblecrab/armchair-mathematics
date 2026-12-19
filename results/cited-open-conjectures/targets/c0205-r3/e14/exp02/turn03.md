```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195

# Let the entrance triple vary in the SAT instance. An UNSAT exit orbit
# then excludes every compatible entrance triple, not just the sampled one.
V = range(42)
B = [(v-1)%3 if v<21 else (v-21)%3 for v in V]
E = sorted({e for j in range(21) for d in (0,1,4,14,16)
            for p,l in [((j+d)%21,21+j)] for e in [(p,l),(l,p)]})
X = tuple(e for e in E if B[e[0]]==0 and B[e[1]]!=0)
Y = tuple(e for e in E if B[e[0]]!=1 and B[e[1]]==1)
C = set(X)&set(Y)
def triples(F):
    return [t for t in combinations(F,3)
            if len({x for x,y in t})==3 and len({y for x,y in t})==3]
T, H = triples(X), triples(Y)
entrances = Counter(tuple(e for e in h if e in C) for h in H)
perms = [[21*(v//21)+(a*(v%21)+b)%21 for v in V]
         for a in (1,4,16) for b in range(0,21,3)]
def orbit(t):
    return {tuple(sorted((p[x],p[y]) for x,y in t)) for p in perms}
reps = {k:[] for k in range(4)}
seen = set()
for t in T:
    if t not in seen:
        O = orbit(t)
        seen.update(O)
        c = tuple(e for e in t if e in C)
        reps[len(c)].append((t,len(O)*entrances[c]))
assert [sum(w for t,w in reps[k]) for k in reps]==[132496,85176,13104,364]
print("exit orbits by overlap:",[len(reps[k]) for k in reps],flush=True)

pool = IDPool()
edge = {e:pool.id(('e',e)) for e in E}
cnf = []
def atmost(vs,k):
    return CardEnc.atmost(vs,k,vpool=pool,encoding=EncType.seqcounter).clauses
for F in (X,Y):
    lits = [edge[e] for e in F]
    cnf.extend(atmost(lits,3))
    cnf.extend(CardEnc.atleast(lits,3,vpool=pool,encoding=EncType.seqcounter).clauses)
    for e,f in combinations(F,2):
        if e[0]==f[0] or e[1]==f[1]:
            cnf.append([-edge[e],-edge[f]])
high = {}
for v in V:
    for side in (0,1):
        a = [edge[e] for e in E if e[side]==v]
        assert len(a)==5
        h = high[v,side] = pool.id(('h',v,side))
        cnf.extend(list(c) for c in combinations(a,3))  # degree >=3
        cnf.extend([-h,*c] for c in combinations(a,2)) # high => degree >=4
        cnf.extend([h,*(-z for z in c)] for c in combinations(a,4))
    cnf.append([high[v,0],high[v,1]])  # no (3,3)
cnf.extend(CardEnc.atleast(list(edge.values()),147,vpool=pool,
                           encoding=EncType.cardnetwrk).clauses)

# Inactive witnesses can be represented by empty U and A. For active
# witnesses, U subset A, |A\U|<=2, and no selected arc but e leaves U
# for V\A. Boundary arcs have their prescribed matching witnesses.
for e in E:
    if e in X or e in Y:
        continue
    x,y = e
    U = [pool.id(('u',e,v)) for v in V]
    A = [pool.id(('a',e,v)) for v in V]
    S = {v:pool.id(('s',e,v)) for v in V if v not in e}
    cnf.extend(atmost(list(S.values()),2))
    cnf.append([-edge[e],-high[x,0],-high[y,1],U[x]])
    cnf.append([-A[y]])
    for v in V:
        cnf.append([-U[v],A[v]])
        if v in S:
            cnf.append([-A[v],U[v],S[v]])
    for a,b in E:
        if (a,b)!=e and a!=y and b!=x:
            cnf.append([-U[a],-edge[a,b],A[b]])

# Since each exit orbit is represented, forbid its noncanonical triples.
canonical = {t for r in reps.values() for t,w in r}
for t in T:
    if t not in canonical:
        cnf.append([-edge[e] for e in t])
cuts = [s for i in range(3) for s in combinations(V,i)]
def reach(g,x,s):
    R,q = {x},[x]
    for a in q:
        for b in g[a]-s-R:
            R.add(b)
            q.append(b)
    return R
def inspect(sol):
    m = {a for a in sol.get_model() if a>0}
    D = [e for e in E if edge[e] in m]
    out,inc = [set() for _ in V],[set() for _ in V]
    for x,y in D:
        out[x].add(y)
        inc[y].add(x)
    bad = set()
    for ss in cuts:
        s = set(ss)
        live = set(V)-s
        root = min(live)
        for g,rev in ((out,False),(inc,True)):
            r = reach(g,root,s)
            if r!=live:
                u,w = (live-r,r) if rev else (r,live-r)
                bad.add(tuple(edge[e] for e in E if e[0] in u and e[1] in w))
    if bad:
        for c in sorted(bad):
            sol.add_clause(list(c))
        return False
    assert len(cuts)==904 and all((len(out[v]),len(inc[v]))!=(3,3) for v in V)
    cert = []
    for x,y in D:
        out[x].remove(y)
        for ss in combinations(sorted(set(V)-{x,y}),2):
            u = reach(out,x,set(ss))
            if y not in u:
                w = set(V)-set(ss)-u
                assert [e for e in D if e[0] in u and e[1] in w]==[(x,y)]
                cert.append((x,y,ss,tuple(sorted(u))))
                break
        else:
            raise AssertionError(('removable',x,y))
        out[x].add(y)
    print("ZERO: P_i=i, L_j=21+j; (tail,head,S,U) for all arcs:",cert,flush=True)
    return True

start = monotonic()
with Cadical195(bootstrap_with=cnf) as sol:
    del cnf
    # Round-robin among overlap sizes; first fix exits only. Every completed
    # UNSAT call permanently blocks that orbit. Try the entire remainder
    # as a single SAT problem periodically to reuse learned clauses.
    queue = [(k,t,w) for j in range(max(map(len,reps.values()))) for k in (3,0,2,1)
             for t,w in reps[k][j:j+1]]
    covered,done = Counter(),Counter()
    def attempt(assumptions,conf):
        sol.conf_budget(conf)
        r = sol.solve_limited(assumptions=assumptions)
        if r is True and not inspect(sol):
            return None
        return r
    winner = False
    for budget in (250,1000,4000,16000,64000):
        later = []
        for i,(k,t,w) in enumerate(queue):
            if monotonic()-start>242:
                break
            a = [edge[e] for e in t]
            r = attempt(a,budget)
            if r is True:
                winner = True
                break
            if r is False:
                sol.add_clause([-z for z in a])
                covered[k]+=w
                done[k]+=1
            else:
                later.append((k,t,w))
            if (i+1)%24==0:
                g = attempt([],min(1500,budget*2))
                if g is False:
                    print("GLOBAL UNSAT: every compatible pair excluded at defect zero",flush=True)
                    queue = []
                    break
                if g is True:
                    winner = True
                    break
        print("budget",budget,"elapsed",round(monotonic()-start,1),
              "excluded exit orbits",[done[k] for k in range(4)],
              "excluded labeled pairs",[covered[k] for k in range(4)],flush=True)
        if winner or not queue or monotonic()-start>242 or not later:
            break
        queue = later
```
