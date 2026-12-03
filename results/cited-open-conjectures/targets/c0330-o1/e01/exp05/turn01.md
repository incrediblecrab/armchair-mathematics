```python
from itertools import combinations as comb, permutations
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m -= b

def search(s, sizes, seconds):
    start = monotonic()
    C = list(range(s))
    X = list(range(s, s+4))
    A, n = [], s+4
    for a in sizes:
        A.append(list(range(n, n+a)))
        n += a
    m = n-s
    rhs = s*(s-1)//2 + s*m + (5*m+1)//6
    edges = list(comb(range(n), 2))
    E = {}                         # 0 = fixed absent, -1 = fixed present
    num = 0
    for i,j in edges:
        if i in X or j in X:
            num += 1
            E[i,j] = num
        else:
            E[i,j] = -int(i in C or j in C or any(i in a and j in a for a in A))
    free = num
    fixed = sum(v == -1 for v in E.values())
    def edge(i,j):
        return E[min(i,j),max(i,j)]
    solver = Solver(name='g4')
    put = solver.add_clause
    def fresh():
        nonlocal num
        num += 1
        return num
    def card(lits, bound, lower=False, guard=()):
        nonlocal num
        enc = (CardEnc.atleast if lower else CardEnc.atmost)(
            lits=lits, bound=bound, top_id=num, encoding=EncType.seqcounter)
        num = max(num, enc.nv)
        for cl in enc.clauses:
            put(list(guard)+cl)
    card(list(range(1,free+1)), rhs-1-fixed)
    # A vertex of degree s in a saturated graph forces its s neighbors
    # to be universal: every nonneighbor needs a common s-clique.
    for i in range(n):
        inc = [edge(i,j) for j in range(n) if i != j]
        d = s+1-inc.count(-1)
        ls = [v for v in inc if v>0]
        if d>len(ls):
            put([])
        elif d>0:
            card(ls,d,True)
    # A universal core vertex at s=4 reduces to the proved s=3 case.
    # At larger s this searches core-reduced representatives.
    for c in C:
        put([-edge(c,x) for x in X])
    def sortrow(i,j):
        for a in range(16):
            for b in range(a):
                put([edge(t,x)*(-1 if mask>>k&1 else 1)
                     for t,mask in ((i,a),(j,b)) for k,x in enumerate(X)])
    for group in [C]+A:
        for i,j in zip(group,group[1:]):
            sortrow(i,j)
    for a,b in zip(A,A[1:]):
        if len(a)==len(b):
            sortrow(a[0],b[0])
    pairs = list(comb(range(4),2))
    for mask in range(64):
        if any(sum(((mask>>pairs.index(tuple(sorted((p[i],p[j])))))&1)<<k
                   for k,(i,j) in enumerate(pairs)) < mask
               for p in permutations(range(4))):
            put([edge(X[i],X[j])*(-1 if mask>>k&1 else 1)
                 for k,(i,j) in enumerate(pairs)])

    auto = {tuple(sorted((i,j))) for a,b in comb(A,2) if len(a)+len(b)>=5
            for i in a for j in b}
    need = [e for e in edges if E[e]!=-1 and e not in auto]
    # Every edge of the target lies in a K_(s+2). Encode this necessary
    # condition before generating any of the more expensive path constraints.
    terms = {e:set() for e in need}
    for V in comb(range(n),s+2):
        ps = list(comb(V,2))
        missing = [e for e in ps if E[e]==0]
        if len(missing)>1:
            continue
        F = frozenset(E[e] for e in ps if E[e]>0)
        for e in (missing or ps):
            if e in terms:
                terms[e].add(F-{E[e]})
    conj = {}
    for e,ts in terms.items():
        if frozenset() in ts:
            continue
        out = [E[e]] if E[e]>0 else []
        minimal = []
        for t in sorted(ts,key=lambda t:(len(t),tuple(sorted(t)))):
            if any(u<=t for u in minimal):
                continue
            minimal.append(t)
            if len(t)==1:
                out.extend(t)
            else:
                if t not in conj:
                    v=conj[t]=fresh()
                    for z in t:
                        put([-v,z])
                out.append(conj[t])
        put(out)

    allv = (1<<n)-1
    cm = (1<<s)-1
    xm = 15<<s
    am = [sum(1<<v for v in a) for a in A]
    fives = [(p,sum(1<<i for i in p)) for p in comb(range(n),5)]
    def witness(nb, added=None):
        promoted = 0 if added is None else sum(1<<i for i in added)
        special = xm|promoted
        core = cm & ~special
        petals = [a & ~special for a in am]
        cliques=[(0,allv)]
        for i in bits(special):
            cliques += [(t|1<<i,z&nb[i]) for t,z in cliques if z>>i&1]
        def extend(p,left):
            if not left:
                return p
            for v in bits(left & nb[p[-1]]):
                ans=extend(p+(v,),left^(1<<v))
                if ans:
                    return ans
        for p,pm in fives:
            z=allv
            for v in p:
                z &= nb[v]
            if z.bit_count()<s:
                continue
            for t,h in cliques:
                if t & ~z:
                    continue
                q=z&h
                a=max((q&b for b in petals), key=int.bit_count, default=0)
                centers=t|(q&core)|a
                if centers.bit_count()<s:
                    continue
                for v in p:
                    path=extend((v,),pm^(1<<v))
                    if path:
                        return list(bits(centers))[:s],path
                break
        return None

    forced = set()
    def demand(e):
        # If e is absent, encode an actual center and ordered path in G+e.
        # The endpoints of e must participate, since the base host is H-free.
        guard = [E[e]] if E[e]>0 else []
        h=[fresh() for _ in range(n)]
        path=[[fresh() for _ in range(n)] for _ in range(5)]
        take=[fresh() for _ in range(n)]
        card(h,s,True,guard)
        for row in path:
            put(guard+row)
            card(row,1)
        for i in range(n):
            col=[r[i] for r in path]
            card(col+[h[i]],1)
            for z in col+[h[i]]:
                put([-z,take[i]])
            put([-take[i],h[i]]+col)
        for i in e:
            put(guard+[take[i]])
        for i,j in edges:
            if (i,j)==e or E[i,j]==-1:
                continue
            tail=[E[i,j]] if E[i,j] else []
            put([-h[i],-take[j]]+tail)
            put([-h[j],-take[i]]+tail)
            for r in range(4):
                put([-path[r][i],-path[r+1][j]]+tail)
                put([-path[r][j],-path[r+1][i]]+tail)
        for i in range(n):
            for j in range(i):
                put([-path[0][i],-path[4][j]])

    models=freecuts=0
    try:
        while monotonic()-start<seconds:
            solver.conf_budget(1800)
            res=solver.solve_limited()
            if res is None:
                continue
            if not res:
                return ('EXCLUDED',models,freecuts,len(forced))
            models+=1
            pos={v for v in solver.get_model() if 0<v<=free}
            nb=[0]*n
            for (i,j),v in E.items():
                if v==-1 or v in pos:
                    nb[i]|=1<<j
                    nb[j]|=1<<i
            w=witness(nb)
            if w:
                h,p=w
                used=list(comb(h,2))+[(i,j) for i in h for j in p]+list(zip(p,p[1:]))
                put(sorted({-edge(i,j) for i,j in used if edge(i,j)>0}))
                freecuts+=1
                continue
            for e in need:
                if e in forced or E[e] in pos:
                    continue
                i,j=e
                nb[i]^=1<<j
                nb[j]^=1<<i
                w=witness(nb,e)
                nb[i]^=1<<j
                nb[j]^=1<<i
                if w is None:
                    forced.add(e)
                    demand(e)
                    break
            else:
                cert=[]
                for (i,j),v in E.items():
                    if v!=-1 and v not in pos:
                        nb[i]^=1<<j
                        nb[j]^=1<<i
                        w=witness(nb,(i,j))
                        assert w is not None
                        cert.append(((i,j),w))
                        nb[i]^=1<<j
                        nb[j]^=1<<i
                return ('COUNTEREXAMPLE',s,sizes,n,fixed+len(pos),rhs,
                        [e for e,v in E.items() if v==-1 or v in pos],cert)
        return ('UNRESOLVED',models,freecuts,len(forced))
    finally:
        solver.delete()

start=monotonic()
layouts=[(1,4),(2,3),(3,3),(2,4),(3,4),(4,4),
         (1,),(2,),(3,),(4,),(1,3),(2,2),(2,3,3),(3,3,3)]
for s in (4,5):
    for layout in layouts:
        left=267-(monotonic()-start)
        if left<4:
            break
        result=search(s,layout,min(10,left))
        print(s,layout,result,flush=True)
        if result[0]=='COUNTEREXAMPLE':
            raise SystemExit
```
