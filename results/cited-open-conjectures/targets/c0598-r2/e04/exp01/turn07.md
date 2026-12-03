```python
from itertools import permutations, combinations
from collections import Counter
import time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(H,A):
    return tuple(s|((A>>i&1)<<len(H)) for i,s in enumerate(H))+(A,)

def p6(H):
    def grow(v,av,n):
        cand=av&H[v]
        return bool(cand) if n==1 else any(grow(w,av&~(H[v]|1<<w),n-1) for w in bits(cand))
    return any(grow(i,((1<<len(H))-1)^(1<<i),5) for i in range(len(H)))

def comps(H):
    todo=(1<<len(H))-1
    while todo:
        C=q=todo&-todo
        while q:
            b=q&-q
            q^=b
            a=H[b.bit_length()-1]&~C
            C|=a
            q|=a
        yield C
        todo^=C

def hard(H,C):
    while C.bit_count()>1:
        D={v:(H[v]|1<<v)&C for v in bits(C)}
        v=next((v for v in D if any(w!=v and not D[v]&~D[w] for w in D)),None)
        if v is None:
            return True
        C^=1<<v
    return False

def probe(H,C,d,deadline):
    s=len(H)
    U=(1<<s)-1
    D=[a|1<<v for v,a in enumerate(H)]
    types=[A for A in range(1<<s) if A.bit_count()<d and not p6(add(add(H,A),1<<s))]
    V=IDPool()
    cnf=[]
    def var(key):
        return V.id(key)
    def upper(xs,k):
        if k<0:
            cnf.append([])
        elif k<len(xs):
            cnf.extend(CardEnc.atmost(xs,k,vpool=V,encoding=EncType.seqcounter).clauses)
    def equiv_or(lits):
        z=var(("or",tuple(sorted(set(lits)))))
        if z not in defined:
            defined.add(z)
            cnf.append([-z]+lits)
            cnf.extend([[z,-t] for t in lits])
        return z
    defined=set()
    def meet(lits):
        return -equiv_or([-t for t in lits])
    K=lambda A,k:var(("mult",A,k))
    for A in types:
        for k in range(2,d+1):
            cnf.append([-K(A,k),K(A,k-1)])
    copies=[K(A,k) for A in types for k in range(1,d+1)]
    cnf.extend(CardEnc.equals(copies,d,vpool=V,encoding=EncType.seqcounter).clauses)
    for i in range(s):
        upper([K(A,k) for A in types for k in range(1,d+1) if A>>i&1],d-H[i].bit_count())
    for S in comps(H):
        cnf.append([K(A,1) for A in types if A&S])
    h=s
    T={A:s+1+j for j,A in enumerate(types)}
    vals=list(range(s+1))+list(T.values())
    Aof={j:A for A,j in T.items()}
    active=lambda j: [K(Aof[j],1)] if j in Aof else []
    # Only use known edges for the cops, even if a completion would add
    # more. Each type position represents one entrance to S from N_R(h).
    adj=[{v} for v in vals]
    for v in range(s):
        adj[v].update(bits(H[v]))
    for A,j in T.items():
        adj[h].add(j)
        adj[j].add(h)
        for v in bits(A):
            adj[v].add(j)
            adj[j].add(v)
    foot=D+[0]+types
    E=lambda v,r:var(("E",v,r))
    for v in vals:
        cnf.append([-x for x in active(v)]+[E(v,r) for r in bits(C)])
        for r in bits(C):
            if foot[v]>>r&1:
                cnf.append([-E(v,r)])
            if v in Aof:
                cnf.append([-E(v,r),K(Aof[v],1)])
    # If two T types have no P6-free realization with either choice of
    # their mutual edge, forbid their simultaneous occurrence.
    for i,A in enumerate(types):
        for B in types[i:]:
            J=add(add(H,0),A|1<<h)
            if all(p6(add(J,B|1<<h|e<<(s+1))) for e in (0,1)):
                cnf.append([-K(A,2)] if A==B else [-K(A,1),-K(B,1)])
    touch={}
    def back(p,S):
        S&=C
        if (p,S) not in touch:
            touch[p,S]=equiv_or([E(p,r) for r in bits(S)])
        return touch[p,S]
    reset={}
    def reset_ok(w,S):
        # If h moved to Y, it can return to h on the next turn. After
        # every such reset (h,p), a continuing robber must reach E[p].
        S&=C
        if (w,S) not in reset:
            reset[w,S]=meet([equiv_or([-a for a in active(p)]+[back(p,S)]) for p in adj[w]])
        return reset[w,S]
    after={}
    def release(w,Y,r):
        key=w,Y,r
        if key in after:
            return after[key]
        options=[reset_ok(w,D[q]) for q in bits(C&D[r]&~(foot[w]|Y))]
        if w!=h:
            for A in types:
                if not A>>r&1 or (w<s and A>>w&1):
                    continue
                need=1+int(A==Y or Aof.get(w)==A)
                options.append(meet([K(A,need),reset_ok(w,A)]))
        after[key]=equiv_or(options)
        return after[key]
    for v in vals:
        for r in bits(C&~foot[v]):
            if C&~foot[v]==1<<r and v<s:
                cnf.append([-E(v,r)]+[K(A,1) for A in types if A>>r&1])
            for w in adj[v]:
                prem=[-E(v,r)]+[-x for x in active(w)]
                cnf.append(prem+[back(w,D[r])])
                for Y in types:
                    cnf.append(prem+[-K(Y,1),release(w,Y,r)])
    def image(A,p):
        return sum(1<<p[i] for i in bits(A))
    aut=[p for p in permutations(range(s)) if all(image(H[i],p)==H[p[i]] for i in range(s))]
    assert all(image(C,p)==C for p in aut)
    hist=Counter()
    examples=[]
    nlabel=0
    with Solver(name="cadical195",bootstrap_with=cnf) as sol:
        while time.monotonic()<deadline:
            sol.conf_budget(30000)
            res=sol.solve_limited()
            if res is None:
                continue
            if not res:
                return True,nlabel,hist,examples
            model={v for v in sol.get_model() if v>0}
            L=tuple(A for A in types for k in range(1,d+1) if K(A,k) in model)
            assert len(L)==d
            orbit={tuple(sorted(image(A,p) for A in L)) for p in aut}
            for B in orbit:
                cnt=Counter(B)
                sol.add_clause([-K(A,k) for A,k in cnt.items()])
            nlabel+=len(orbit)
            hist[len(set(L))]+=1
            if len(examples)<4:
                examples.append(min(orbit))
    return False,nlabel,hist,examples

end=time.monotonic()+274
atlas=nx.graph_atlas_g()
for s,d,budget in [(4,8,7),(5,7,28),(6,6,6),(6,7,6)]:
    for G in atlas:
        if len(G)!=s:
            continue
        H=tuple(sum(1<<j for j in G[i]) for i in range(s))
        if p6(H):
            continue
        C=next((m for m in comps(H) if hard(H,m)),None)
        if C is None:
            continue
        if s==6 and C.bit_count()==6 and sum(1 for _ in G.edges)>8:
            continue
        now=time.monotonic()
        if now>=end-2:
            break
        result=probe(H,C,d,min(end,now+budget))
        print("n,d,S graph6,C mask:",s+d+1,d,nx.to_graph6_bytes(G,header=False).strip().decode(),hex(C),
              "exhausted,labeled multisets,orbits by distinct types,examples:",result,flush=True)
    if time.monotonic()>=end-2:
        break
```
