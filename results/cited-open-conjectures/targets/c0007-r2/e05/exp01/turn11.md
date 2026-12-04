```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4

# The certified 211 reduction leaves the full-slot branch. Split that
# branch by its unordered rooted graph, keeping the order existential.
# An order obstruction on a common-red side rules out *every* completion
# containing its blue edges, not just the particular graph examined.
start=monotonic()
V=tuple(range(25))
pairs=list(combinations(V,2))
ix={ab:i for i,ab in enumerate(pairs)}
def edge(a,b): return (a,b) if a<b else (b,a)

def templates():
    maps=[[sum((1<<q[i]) for i in range(4) if m>>i&1) for m in range(16)]
          for q in permutations(range(4))]
    H=[m for m in range(1,16) if m.bit_count()>1]
    result=[]
    for sz in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
        sing=tuple(1<<j for j in range(4) for _ in range(sz[j]))
        orb=set()
        for h in combinations_with_replacement(H,21-len(sing)):
            if all(sum(m>>i&1 for m in h)==7-sz[i] for i in range(4)):
                orb.add(min(tuple(sorted(a[x] for x in sing+h)) for a in maps))
        result.extend(sorted(orb))
    return result

def abstraction(seq):
    p=IDPool()
    B={ab:p.id() for ab in pairs}
    F=p.id()
    C=[[-F]]
    ms=(0,)*4+seq
    facts={}
    for a,b in pairs:
        if a<4: facts[a,b]=bool(b>=4 and ms[b]>>a&1)
        elif ms[a]==ms[b] and ms[a].bit_count()==1: facts[a,b]=True
    for ab,z in facts.items(): C.append([B[ab] if z else -B[ab]])
    X={ab:(-F if facts[ab] else F) if ab in facts else x for ab,x in B.items()}
    def OR(xs):
        xs=list(dict.fromkeys(x for x in xs if x!=F))
        if -F in xs:return -F
        if not xs:return F
        if len(xs)==1:return xs[0]
        z=p.id()
        C.append([-z]+xs)
        C.extend([[z,-x] for x in xs])
        return z
    def AND(xs):return -OR([-x for x in xs])
    def am(xs,k):
        k-=xs.count(-F)
        xs=[x for x in xs if abs(x)!=F]
        if k<0:C.append([])
        elif k<len(xs):C.extend(CardEnc.atmost(xs,bound=k,vpool=p).clauses)
    def atleast(xs,k):am([-x for x in xs],len(xs)-k)
    extras=[]
    for v in range(4,25):
        ex=[p.id() for _ in range(5)]
        ys=[X[edge(u,v)] for u in V if u!=v]+[-x for x in ex]
        am(ys,12);atleast(ys,12)
        C.extend([[-b,a] for a,b in zip(ex,ex[1:])])
        extras+=ex
    am(extras,5);atleast(extras,5)
    for k,color in [(5,1),(6,-1)]:
        for q in combinations(V,k):
            c=[color*X[ab] for ab in combinations(q,2)]
            if -F not in c:C.append([x for x in c if x!=F])
    # Red codegree <=12 is the supplied R(3,6) upper bound. On a
    # definite root pair also impose the peeling floor on its entire side.
    for a,b in pairs:
        if X[a,b]==-F:continue
        common=[AND([-X[edge(a,v)],-X[edge(b,v)]]) for v in V if v not in (a,b)]
        l=len(C);am(common,12)
        if X[a,b]!=F:
            for c in C[l:]:c.append(X[a,b])
        if b<4:
            side=[v for v in V if v not in (a,b)
                  and X[edge(a,v)]==F and X[edge(b,v)]==F]
            m=len(side)
            if m>=6:am([X[ab] for ab in combinations(side,2)],4*m-10)
            for v in side:am([-X[edge(v,u)] for u in side if u!=v],5)
    # Choose the lexicographically least adjacency matrix among permutations
    # of equal-mask outsiders. This is NOT a restriction on the host order.
    for a in range(4,24):
        b=a+1
        if ms[a]!=ms[b]:continue
        eq=-F
        for v in V:
            if v in (a,b):continue
            u,w=X[edge(a,v)],X[edge(b,v)]
            if u==w:continue
            C.append([-eq,-u,w])
            eq=AND([eq,OR([-u,w]),OR([u,-w])])
    return C,B,facts

def order_cnf(vertices,blue):
    # Positive guard x means that blue edge must be respected. The order
    # variables are a transitive tournament. Every directed traversal
    # a,f,b,e,c,d contributes exactly the comparison chain a<b<c<d<e<f.
    verts=tuple(sorted(vertices)); S=set(verts)
    edges=sorted(ab for ab in blue if ab[0] in S and ab[1] in S)
    guarded={ab:i+1 for i,ab in enumerate(edges)}
    P=IDPool(start_from=1+len(edges))
    lt={ab:P.id() for ab in combinations(verts,2)}
    def less(a,b):return lt[a,b] if a<b else -lt[b,a]
    C=[]
    for a,b,c in combinations(verts,3):
        x,y,z=lt[a,b],lt[b,c],lt[a,c]
        C.extend([[-x,-y,z],[x,y,-z]])
    N={v:[] for v in verts}
    for a,b in edges:N[a].append(b);N[b].append(a)
    for b in verts:
        for e in N[b]:
            for f in N[b]:
                if e==f:continue
                for a in N[f]:
                    if a in (b,e):continue
                    for c in N[e]:
                        if c in (a,b,f):continue
                        for d in N[c]:
                            if d in (a,b,e,f):continue
                            path=((a,f),(f,b),(b,e),(e,c),(c,d))
                            cmp=((a,b),(b,c),(c,d),(d,e),(e,f))
                            C.append([-guarded[edge(*ab)] for ab in path]+[-less(*ab) for ab in cmp])
    return C,guarded,less

def audit(q,blue,t):
    n=len(q)
    red={ab for ab in combinations(range(n),2) if edge(q[ab[0]],q[ab[1]]) not in blue}
    paths=sum(not red.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
              for a,b,c,d,e,f in combinations(range(n),6))
    assert paths==0
    if n==25:
        K=sum(all(ab in red for ab in combinations(v,2)) for v in combinations(range(n),5))
        mask=sum(1<<ix[ab] for ab in red)
        assert len(red)==210 and K==0
        print('VERIFIED',t,hex(mask),'red K5',K,'blue AP6',paths,'order',q,flush=True)
        raise SystemExit

def ordering(vertices,blue,t,limit,proof):
    C,Z,less=order_cnf(vertices,blue)
    with Glucose4(bootstrap_with=C) as s:
        h=list(Z.values())
        s.conf_budget(limit)
        r=s.solve_limited(assumptions=h)
        if r:
            M=set(s.get_model())
            q=sorted(vertices,key=lambda a:sum(less(b,a) in M for b in vertices if a!=b))
            audit(q,blue,t)
            return True,(),None
        if r is None:return None,(),None
        core=set(s.get_core())
        H=tuple(ab for ab,x in Z.items() if x in core)
    # A proof certificate for a subcase is generated with the core's blue
    # edges alone and branch units in the original CNF, not as assumptions.
    if not proof:return False,H,None
    cc,zz,_=order_cnf(vertices,H)
    cc+=[[x] for x in zz.values()]
    with Glucose4(bootstrap_with=cc,with_proof=True) as ss:
        ss.conf_budget(limit*3)
        if ss.solve_limited() is not False:return False,H,None
        raw=ss.get_proof() or []
    digest=sha256();cnt=0
    with Glucose4(bootstrap_with=cc) as ck:
        for line in raw:
            if line.startswith('d'):continue
            c=list(map(int,line.split()));assert c.pop()==0
            assert not ck.propagate(assumptions=[-x for x in c])[0]
            ck.add_clause(c);cnt+=1;digest.update((line+'\n').encode())
        assert not ck.propagate()[0]
    return False,H,(cnt,digest.hexdigest())

T=templates()
for t in (3,4,7,8,9,11,14,15):
    if monotonic()-start>257:break
    C,B,facts=abstraction(T[t])
    since=monotonic();counts=Counter();tested=set();certs=0
    with Glucose4(bootstrap_with=C) as gs:
        for iteration in range(80):
            gs.conf_budget(18000)
            res=gs.solve_limited()
            if res is not True:
                print('abstract search',t,'exhausted' if res is False else 'UNKNOWN',
                      'after',iteration,'models',flush=True)
                break
            M=set(gs.get_model())
            blue=frozenset(ab for ab,x in B.items() if x in M)
            assert len(blue)==90
            N={i:set(v for v in V if v!=i and edge(i,v) not in blue) for i in V}
            # Start with definite root sides, then all other 11/12-sides,
            # then root neighbourhoods. Local UNSAT is a hereditary cut.
            S1={tuple(sorted(N[a]&N[b])) for a,b in combinations(range(4),2)}
            S2={tuple(sorted(N[a]&N[b])) for a,b in pairs if (a,b) not in blue and len(N[a]&N[b])>=11}
            S3={tuple(sorted(N[a])) for a in range(4)}
            groups=[sorted(S1,key=lambda s:-len(s)),sorted(S2-S1,key=lambda s:-len(s)),sorted(S3),[V]]
            cut=False
            for group in groups:
                for side in group:
                    S=set(side)
                    es=tuple(sorted(ab for ab in blue if ab[0] in S and ab[1] in S))
                    if (side,es) in tested:continue
                    lim=2500 if len(S)<=12 else (5000 if len(S)<25 else 12000)
                    r,H,proof=ordering(side,blue,t,lim,certs==0 and len(S)<=12)
                    counts[(len(S),str(r))]+=1
                    if r is not None:tested.add((side,es))
                    if r is False:
                        gs.add_clause([-B[ab] for ab in H])
                        if proof:
                            mask=sum(1<<ix[ab] for ab in H)
                            print('210 full-slot order obstruction; template',t,
                                  'vertices (0-based)',side,'required blue mask',hex(mask),
                                  'RUP additions, SHA256',proof,flush=True)
                            certs+=1
                        cut=True;break
                    if monotonic()-since>23:break
                if cut or monotonic()-since>23:break
            if not cut:
                # This enumeration block is NOT an order exclusion if an
                # oracle timed out. Do not report exhaustion as a proof.
                gs.add_clause([-B[ab] for ab in blue if ab not in facts])
                counts['unresolved whole graph']+=1
            if monotonic()-since>23:break
    print('template',t,'order-test counts',dict(counts),'elapsed',round(monotonic()-start,1),flush=True)
```
