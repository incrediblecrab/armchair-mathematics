```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

V = tuple(range(14))
A, B = set(V[:7]), set(V[7:])
K, L, S = {7,11,12}, {1,5,6}, {4,13}
T = {(8,0),(9,2),(10,3)}
named = {(11,12),(12,4),(11,7),(7,0),(0,3),(3,4),
         (11,13),(13,5),(5,2),(2,4)}
baseH = T | {(7,0),(8,1),(11,4),(12,4),(13,5),(13,6)}
pairs = [(u,v) for u in V for v in V if u != v]

def allowed(e,H):
    u,v=e
    return not ((u in B and v in A and e not in H)
                or (u in K and v not in K|S and e!=(7,0))
                or (v in L and u not in L|S and e!=(8,1)))

# Three A->B arcs are forced by the margins. They must be a matching:
# deleting a vertex cover of size two traps the surviving A vertices in their sheet.
def internal_count(side, ends, H, required):
    vv=sorted(side)
    if side==A:
        rs=[3-(x in ends) for x in vv]
        cs=[4-sum(y==x for _,y in H) for x in vv]
    else:
        rs=[4-sum(y==x for y,_ in H) for x in vv]
        cs=[3-(x in ends) for x in vv]
    opts=[]
    for u,r in zip(vv,rs):
        js=[j for j,v in enumerate(vv) if v!=u and allowed((u,v),H)]
        must={j for j,v in enumerate(vv) if (u,v) in required}
        opts.append([p for p in combinations(js,r) if must.issubset(p)])
    @lru_cache(None)
    def back(i,rem):
        if i==7:
            return int(not any(rem))
        ans=0
        for js in opts[i]:
            if all(rem[j]>0 for j in js):
                nxt=list(rem)
                for j in js:
                    nxt[j]-=1
                ans+=back(i+1,tuple(nxt))
        return ans
    return back(0,tuple(cs))

def counts(H,required):
    assert all(e in H or (e[0] in A)==(e[1] in A) for e in required)
    a=sum(internal_count(A,set(p),H,required) for p in combinations(sorted(A),3))
    b=sum(internal_count(B,set(p),H,required) for p in combinations(sorted(B),3))
    return (a,b,6*a*b)

def solve_screen(H):
    pool=IDPool()
    d={e:pool.id(('arc',e)) for e in pairs}
    E0=[e for e in pairs if allowed(e,H) and e not in T]
    tests=sorted(H-T-{(7,0),(8,1)})
    acts=[]
    seps=[set(p) for k in range(3) for p in combinations(V,k)]
    with Solver(name='g4') as s:
        def card(lits,b,equal):
            enc=CardEnc.equals if equal else CardEnc.atmost
            s.append_formula(enc(lits=lits,bound=b,vpool=pool,encoding=EncType.seqcounter).clauses)
        for e,i in d.items():
            if e in H: s.add_clause([i])
            if not allowed(e,H): s.add_clause([-i])
        for x in V:
            card([i for (u,v),i in d.items() if u==x],3+(x in B),True)
            card([i for (u,v),i in d.items() if v==x],3+(x in A),True)
            if x in A: card([d[x,v] for v in sorted(B)],1,False)
            else: card([d[u,x] for u in sorted(A)],1,False)
        for e in tests:
            act=pool.id(('test',e))
            acts.append(act)
            U=[pool.id((e,'u',v)) for v in V]
            W=[pool.id((e,'w',v)) for v in V]
            Z=[pool.id((e,'s',v)) for v in V]
            for u,w,z in zip(U,W,Z):
                s.add_clause([u,w,z])
                for i,j in [(u,w),(w,z),(u,z)]: s.add_clause([-i,-j])
            card(Z,2,False)
            s.add_clause([-act,U[e[0]]])
            s.add_clause([-act,W[e[1]]])
            for u,v in E0:
                if (u,v)!=e: s.add_clause([-U[u],-W[v],-d[u,v]])
        # All three named bypasses would contradict the local test for 11->4.
        s.add_clause([-acts[tests.index((11,4))]]+[-d[e] for e in sorted(named)])
        def query(sub,robust):
            assumptions=[a if i in sub else -a for i,a in enumerate(acts)]
            rejected=0
            while s.solve(assumptions=assumptions):
                model=set(s.get_model())
                edges={e for e,i in d.items() if i in model}
                if not robust: return edges,rejected
                # Contract every other sheet to one undeletable vertex 14.
                # Any failed reachability here also fails in the actual lift.
                f=[set() for _ in range(15)]
                r=[set() for _ in range(15)]
                ext=(edges-T)|{(x,14) for x,y in T}|{(14,y) for x,y in T}
                for x,y in ext: f[x].add(y); r[y].add(x)
                clauses=set()
                for z in seps:
                    live=set(range(15))-z
                    for rev,adj in enumerate((f,r)):
                        seen={14}; todo=[14]
                        while todo:
                            new=(adj[todo.pop()]&live)-seen
                            seen.update(new); todo.extend(new)
                        if seen!=live:
                            p,q=seen,live-seen
                            if rev: p,q=q,p
                            clauses.add(tuple(d[u,v] for u,v in E0 if u in p and v in q))
                if not clauses: return edges,rejected
                for c in sorted(clauses): s.add_clause(list(c))
                rejected+=1
            return None,rejected
        alltests=set(range(len(tests)))
        raw,_=query(alltests,False)
        print("local witnesses for all five without connectivity:",raw is not None,flush=True)
        for size in range(len(tests),-1,-1):
            ok=[]
            first=None
            badmodels=0
            for sub in combinations(range(len(tests)),size):
                edges,n=query(set(sub),True)
                badmodels+=n
                if edges is not None:
                    ok.append(tuple(tests[i] for i in sub))
                    if first is None: first=edges
            print("five-arc local test with folded connectivity: size",size,
                  "passing subsets",ok,"disconnected models cut",badmodels,flush=True)
            if first is not None:
                print("first attaining filling row masks",
                      [sum(1<<v for u,v in first if u==x) for x in V],flush=True)
                break

for extra in [(9,3),(10,2)]:
    H=baseH|{extra}
    allc=counts(H,set())
    blocked=counts(H,named)
    print("extra",extra,"internal A,B totals and labeled fillings",allc,
          "retaining named triple",blocked,"survive named screen",allc[2]-blocked[2],flush=True)
    solve_screen(H)
```
