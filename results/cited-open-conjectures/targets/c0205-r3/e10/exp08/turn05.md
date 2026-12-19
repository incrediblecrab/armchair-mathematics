```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

V = range(14)
A, B = set(range(7)), set(range(7,14))
K, L, S0 = {7,11,12}, {1,5,6}, {4,13}
T = [(8,0),(9,2),(10,3)]
baseH = set(T) | {(7,0),(8,1),(11,4),(12,4),(13,5),(13,6)}
P = list(permutations(range(4)))
der = [p for p in P if all(i!=p[i] for i in range(4))]
def conj(p,g):
    r = [0]*4
    for i in range(4): r[g[i]]=g[p[i]]
    return tuple(r)
def quotient_ok(ps):
    # Fewer than three exits from a union of sheets can be killed at their tails.
    for k in (1,2,3):
        for J in combinations(range(4),k):
            if sum(p[i] not in J for p in ps for i in J)<3:
                return False
    return True

n=56
seps=[s for k in range(3) for s in combinations(range(n),k)]
full=(1<<len(seps))-1
live=[sum(1<<j for j,s in enumerate(seps) if v not in s) for v in range(n)]
roots=[]
left=full
for mask in live:
    roots.append(left&mask)
    left &= ~mask

def missing(pred):
    seen=roots[:]
    while True:
        changed=False
        for v,neigh in enumerate(pred):
            x=seen[v]
            for w in neigh: x |= seen[w]
            x &= live[v]
            if x!=seen[v]:
                seen[v]=x
                changed=True
        if not changed: break
    bad=0
    for a,b in zip(live,seen): bad |= a^b
    return bad,seen

def optimize(extra):
    H=baseH|{extra}
    E=[(u,v) for u in V for v in V if u!=v and
       not (u in B and v in A and (u,v) not in H) and
       not (u in K and v not in K|S0 and (u,v)!=(7,0)) and
       not (v in L and u not in L|S0 and (u,v)!=(8,1))]
    pool=IDPool()
    d={e:pool.id(('d',e)) for e in E}
    perm=[[pool.id(('perm',t,j)) for j in range(9)] for t in range(3)]
    acts=[pool.id(('critical',i)) for i in range(4)]
    options=[]
    for i in range(4):
        for u,v in E:
            if (u,v) not in T:
                options.append((14*i+u,14*i+v,d[u,v]))
            else:
                t=T.index((u,v))
                for j,p in enumerate(der):
                    options.append((14*i+u,14*p[i]+v,perm[t][j]))
    with Solver(name='g4') as sat:
        def card(ids,k,eq=True):
            f=CardEnc.equals if eq else CardEnc.atmost
            sat.append_formula(f(lits=ids,bound=k,vpool=pool,
                                 encoding=EncType.seqcounter).clauses)
        for e in sorted(H): sat.add_clause([d[e]])
        for v in V:
            card([i for (u,w),i in d.items() if u==v],3+(v in B))
            card([i for (u,w),i in d.items() if w==v],3+(v in A))
            cross=([d[v,w] for w in sorted(B) if (v,w) in d] if v in A else
                   [d[u,v] for u in sorted(A) if (u,v) in d])
            card(cross,1,False)
        for flags in perm: card(flags,1)
        for js in product(range(9),repeat=3):
            if not quotient_ok([der[j] for j in js]):
                sat.add_clause([-perm[t][j] for t,j in enumerate(js)])
        for i,act in enumerate(acts):
            U=[pool.id(('U',i,x)) for x in range(n)]
            W=[pool.id(('W',i,x)) for x in range(n)]
            Z=[pool.id(('Z',i,x)) for x in range(n)]
            for u,w,z in zip(U,W,Z):
                sat.add_clause([u,w,z])
                for a,b in ((u,w),(w,z),(u,z)): sat.add_clause([-a,-b])
            card(Z,2,False)
            x,y=14*i+extra[0],14*i+extra[1]
            sat.add_clause([-act,U[x]])
            sat.add_clause([-act,W[y]])
            for u,v,flag in options:
                if (u,v)!=(x,y): sat.add_clause([-U[u],-W[v],-flag])

        cuts=set()
        deadline=monotonic()+130
        for r in range(1,5):
            # Sheet relabeling can put any r critical copies at sheets 0,...,r-1.
            sym=pool.id(('sym',r))
            G=[g for g in P if set(g[:r])==set(range(r))]
            for js in product(range(9),repeat=3):
                ps=tuple(der[j] for j in js)
                if any(tuple(conj(p,g) for p in ps)<ps for g in G):
                    sat.add_clause([-sym]+[-perm[t][j] for t,j in enumerate(js)])
            ass=[sym]+[a if i<r else -a for i,a in enumerate(acts)]
            rejected=0
            while monotonic()<deadline:
                if not sat.solve(assumptions=ass):
                    print("extra",extra,"UNSAT for",r,"critical copies in a strong lift;",
                          "exact maximum",r-1,"disconnected models this query",rejected,
                          "distinct connectivity cuts",len(cuts),flush=True)
                    return
                model=set(sat.get_model())
                edges={(x,y) for x,y,f in options if f in model}
                assert len(edges)==196
                out=[[] for _ in range(n)]
                inc=[[] for _ in range(n)]
                for x,y in sorted(edges):
                    out[x].append(y)
                    inc[y].append(x)
                bf,sf=missing(inc)
                br,sr=missing(out)
                if not (bf|br):
                    cert={}
                    for i in range(4):
                        x,y=14*i+extra[0],14*i+extra[1]
                        out[x].remove(y); inc[y].remove(x)
                        bad=missing(inc)[0]|missing(out)[0]
                        if bad: cert[i]=seps[(bad&-bad).bit_length()-1]
                        out[x].append(y); inc[y].append(x)
                    assert set(range(r))<=set(cert)
                    print("extra",extra,"attained",len(cert),"strong on all",len(seps),
                          "deletions; rows",[sum(1<<v for (u,v),f in d.items()
                                                  if u==x and f in model) for x in V],
                          "perms",[der[next(j for j,f in enumerate(row) if f in model)]
                                   for row in perm],"extra-copy separators",cert,flush=True)
                    break
                before=len(cuts)
                for bad,seen,rev in ((bf,sf,False),(br,sr,True)):
                    while bad and len(cuts)-before<32:
                        bit=bad&-bad
                        bad-=bit
                        s=seps[bit.bit_length()-1]
                        reached={v for v in range(n) if seen[v]&bit}
                        other=set(range(n))-reached-set(s)
                        U,W=(other,reached) if rev else (reached,other)
                        cut=tuple(sorted({f for x,y,f in options if x in U and y in W}))
                        assert not any(f in model for f in cut)
                        if cut not in cuts:
                            cuts.add(cut)
                            sat.add_clause(list(cut))
                assert len(cuts)>before
                rejected+=1
            else:
                print("TIME CAP for",extra,"at",r,"rejections",rejected,
                      "cuts",len(cuts),flush=True)
                return
        print("extra",extra,"exact maximum four",flush=True)

print("derangement triples passing sheet-cut requirement:",
      sum(quotient_ok(ps) for ps in product(der,repeat=3)),flush=True)
for extra in [(9,3),(10,2)]:
    optimize(extra)
```
