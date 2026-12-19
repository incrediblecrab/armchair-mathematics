```python
from itertools import combinations
from threading import Timer
from time import monotonic
from collections import Counter
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Determine whether the attained b=2 is optimal: search for exactly ONE
# private (3,3) vertex. This uses the same complete 11-vertex petal.
V = tuple(range(11))
H, P = V[:3], V[3:]
E = [(x,y) for x in V for y in V if x != y and (x in P or y in P)]
fallback = [326,261,515,704,1320,1050,656,100,1081,196,704]

def build(a,b,c,q):
    # A high-out only, B high-in only, C high-both, J joint-low.
    A, B, C, J = set(P[:a]), set(P[a:a+b]), set(P[a+b:-1]), {P[-1]}
    assert len(C)==c and len(J)==1
    lowout, lowin = B|J, A|J
    pool, f = IDPool(), []
    z = {e:pool.id(e) for e in E}
    def atmost(ls,k):
        if k<0:
            f.append([])
        elif k<len(ls):
            f.extend(CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def atleast(ls,k):
        atmost([-l for l in ls],len(ls)-k)
    def exactly(ls,k):
        atmost(ls,k); atleast(ls,k)
    out = {v:[l for (x,y),l in z.items() if x==v] for v in V}
    inc = {v:[l for (x,y),l in z.items() if y==v] for v in V}
    for v in P:
        (exactly if v in lowout else atleast)(out[v],3 if v in lowout else 4)
        (exactly if v in lowin else atleast)(inc[v],3 if v in lowin else 4)
    for h in H:
        f.extend([out[h],inc[h]])
        if q==0 and c==0:
            f.extend([[z[h,y] for y in lowin],[z[x,h] for x in lowout]])
    exactly([l for (x,y),l in z.items() if x in lowout and y in lowin],q)

    heavy = [e for e in E if e[0] not in lowout and e[1] not in lowin]
    cap = a+b+2*c
    atmost([z[e] for e in heavy],cap)
    atmost(sum((out[h] for h in H),[]), cap-4*(a+c)+3*(a+1)-q)
    atmost(sum((inc[h] for h in H),[]), cap-4*(b+c)+3*(b+1)-q)

    # Root is the identification of the six hub half-vertices. Private
    # tail and head half-vertices have distinct IDs, including those of C.
    groups = {}
    for x,y in heavy:
        u = 0 if x in H else x
        v = 0 if y in H else 11+y
        groups.setdefault(tuple(sorted((u,v))),[]).append(z[x,y])
    adj = {}
    for (x,y),ls in groups.items():
        atmost(ls,1)
        if len(ls)==1:
            w = ls[0]
        else:
            w = pool.id()
            f.extend([[-l,w] for l in ls])
            f.append([-w]+ls)
        adj.setdefault(x,[]).append((y,w))
        adj.setdefault(y,[]).append((x,w))
    def cycles(start,path,edges):
        for y,w in adj[path[-1]]:
            if y==start and len(path)>=3 and path[1]<path[-1]:
                f.append([-l for l in edges+[w]])
            elif y>start and y not in path:
                cycles(start,path+[y],edges+[w])
    for v in adj: cycles(v,[v],[])

    # Exact directed cut conditions with protected hub clique.
    full = (1<<11)-1
    vs = [tuple(i for i in V if m>>i&1) for m in range(full+1)]
    for i,j in combinations(V,2):
        rem = full ^ (1<<i) ^ (1<<j)
        m = (rem-1)&rem
        while m:
            t = rem^m
            if len(vs[m])>=2 and len(vs[t])>=2 and not (m&7 and t&7):
                f.append([z[x,y] for x in vs[m] for y in vs[t]])
            m = (m-1)&rem

    for x,y in heavy:
        e = z[x,y]
        T = [pool.id() for v in V]
        S = [pool.id() for v in V]
        f.extend([[-T[x]],[-T[y],e],[-e,T[y]],[-S[x]],[-S[y]]])
        atmost([S[v] for v in V if v not in (x,y)],2)
        for v in V:
            f.extend([[-T[v],-S[v]],[-T[v],e],[-S[v],e]])
        for u in V:
            if u==y: continue
            for v in V:
                if v==x or u==v or (u,v)==(x,y): continue
                cl = [T[u],S[u],-T[v]]
                if (u,v) in z: cl.append(-z[u,v])
                f.append(cl)

    ordered = sorted(E,key=lambda e:(not(e[0] in H or e[1] in H),
                                     not(e[0] in lowout and e[1] in lowin),e))
    idx = {e:i for i,e in enumerate(ordered)}
    for group in (H,sorted(A),sorted(B),sorted(C)):
        for i,j in combinations(group,2):
            def perm(v): return j if v==i else i if v==j else v
            prev = None
            for x,y in ordered:
                w = perm(x),perm(y)
                if idx[x,y] >= idx[w]: continue
                l,r = z[x,y],z[w]
                cond = [] if prev is None else [-prev]
                f.append(cond+[-l,r])
                nxt = pool.id()
                f.extend([cond+[l,r,nxt],cond+[-l,-r,nxt]])
                prev = nxt
    return z,f

def reach(rows,x,ban,e=None):
    seen = front = 1<<x
    while front:
        bit = front & -front; front ^= bit
        u = bit.bit_length()-1
        targets = rows[u]
        if e is not None and u==e[0]: targets &= ~(1<<e[1])
        new = targets & ~ban & ~seen
        front |= new; seen |= new
    return seen

def deletion_sets(n):
    return [sum(1<<v for v in s) for k in range(3) for s in combinations(range(n),k)]

def verify(rows):
    full = (1<<len(rows))-1
    passed = 0
    for s in deletion_sets(len(rows)):
        assert all(reach(rows,v,s)==(full^s) for v in range(len(rows)) if not s>>v&1)
        passed += 1
    return passed

def certificate(rows):
    cert = {}
    dels = deletion_sets(11)
    for x,y in E:
        if rows[x]>>y&1:
            cert[x,y] = next(s for s in dels if not (s>>x&1 or s>>y&1)
                             and not (reach(rows,x,s,(x,y))>>y&1))
    print("local masks incl clique",rows,"strong deletion sets",verify(rows),flush=True)
    print("canonical order: lexicographic absent nonhub arcs, then lexicographic retained nonhub arcs")
    print("retained arc -> separator bitmask",sorted(cert.items()),flush=True)
    R = [0]*35
    for j in range(4):
        def ren(v): return v if v<3 else v+8*j
        for x,y in cert:
            R[ren(x)] |= 1<<ren(y)
    passed = verify(R)
    crit = 0
    for j in range(4):
        def ren(v): return v if v<3 else v+8*j
        for (x,y),s in cert.items():
            cut = sum(1<<ren(v) for v in V if s>>v&1)
            u,v = ren(x),ren(y)
            assert not (reach(R,u,cut,(u,v))>>v&1)
            crit += 1
    degrees = [(sum(row>>i&1 for row in R),R[i].bit_count()) for i in range(35)]
    print("m=4: strong deletion sets",passed,"arcs",sum(r.bit_count() for r in R),
          "verified critical",crit,"(in,out) histogram",sorted(Counter(degrees).items()),
          "joint vertices",[i for i,d in enumerate(degrees) if d==(3,3)],flush=True)

# For one joint vertex h >= max(a,b)+4*c+q and h <= a+b+2*c.
# The former counts >=4 out-arcs per private high tail, >=3 hub
# out-arcs, and exactly 3*(a+1)-q high-to-low arcs; also reverse.
cases = [(a,b,c,q) for a in range(8) for b in range(a,8) for c in range(8)
         for q in range(9) if a+b+c==7 and b+4*c+q<=a+b+2*c]
cases.sort(key=lambda t:(-t[0],t[2],-t[3]))
print("one-joint degree cases up to reversal",cases,flush=True)
best = fallback
start = monotonic()
for num,(a,b,c,q) in enumerate(cases):
    z,f = build(a,b,c,q)
    budget = min(45,max(4,(245-(monotonic()-start))/(len(cases)-num)))
    with Glucose4(bootstrap_with=f) as solver:
        clock = monotonic()
        timer = Timer(budget,solver.interrupt)
        timer.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print((a,b,c,q),{True:"SAT",False:"UNSAT",None:"unresolved"}[ans],
              "clauses",len(f),"conflicts",solver.accum_stats()["conflicts"],
              "seconds",round(monotonic()-clock,2),flush=True)
        if ans:
            model = set(solver.get_model())
            best = [sum(1<<v for v in V if v!=u and
                        ((u in H and v in H) or z[u,v] in model)) for u in V]
            break
certificate(best)
```
