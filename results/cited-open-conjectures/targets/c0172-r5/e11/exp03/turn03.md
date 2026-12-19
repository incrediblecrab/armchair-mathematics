```python
from collections import Counter, defaultdict
from itertools import combinations
from pysat.solvers import Solver

def face(*vs):
    return tuple(sorted(vs))

G = [face(*t) for t in [
    (0,1,2),(0,1,7),(0,7,6),(0,6,5),(0,5,4),(0,4,3),(0,3,2),
    (3,4,11),(3,11,2),(5,4,12),(5,12,6),(1,9,7),(7,9,13),(13,9,8),
    (8,9,1),(4,11,12),(11,12,10),(2,11,10),(6,12,10),(6,10,13),
    (6,13,7),(13,10,8),(2,10,8),(2,8,1)]]
p1 = list(range(14))
p2 = [1,0,2] + list(range(14,25))
p3 = [0,p2[7],1] + list(range(25,36))
K = {p[v] for p in (p1,p2,p3) for v in (3,5,9)}
B = sorted([face(*(p[v] for v in t)) for p,j in [(p1,1),(p2,1),(p3,2)]
            for t in G if not (0 in t and j in t)] +
           [face(0,1,p1[7]),face(0,1,p3[3])])
H = [t for t in B if not K.intersection(t)]
edges = [tuple(combinations(t,2)) for t in B]
ef = defaultdict(list)
N = [set() for _ in range(36)]
for i,es in enumerate(edges):
    for u,v in es:
        ef[u,v].append(i)
        N[u].add(v); N[v].add(u)
assert len(B)==len(set(B))==68 and len(ef)==102 and all(len(q)==2 for q in ef.values())
adj = [{j for e in es for j in ef[e] if j!=i} for i,es in enumerate(edges)]
def patches():
    ps = {(i,) for i in range(len(B))}
    for k in range(1,8):
        if k>=2:
            yield from sorted(ps)
        if k==7: return
        nxt = set()
        for P in ps:
            vs = set().union(*(B[i] for i in P))
            for j in set.union(*(adj[i] for i in P))-set(P):
                if len(vs.intersection(B[j]))==2:
                    nxt.add(tuple(sorted(P+(j,))))
        ps = nxt

pred = []
ids = {}
def atom(tag,q):
    key = tag,tuple(sorted(q))
    if key not in ids:
        ids[key]=len(pred)
        pred.append(key)
    return ids[key]
def bits(js):
    b=0
    for j in js: b |= 1<<j
    return b
def members(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x

R = {t:atom('R',t) for t in H}
allR = bits(R.values())
baseT = [atom('T',q) for q in N]
base = bits(baseT)
def cutdata(P):
    S = {B[i] for i in P}
    mult = Counter(e for i in P for e in edges[i])
    interior = [e for e,a in mult.items() if a==2]
    boundary = [e for e,a in mult.items() if a==1]
    vs = set().union(*S)
    assert len(interior)==len(P)-1 and len(vs)==len(boundary)==len(P)+2
    rim = defaultdict(set)
    for u,v in boundary: rim[u].add(v); rim[v].add(u)
    assert set(rim)==vs and all(len(q)==2 for q in rim.values())
    start=min(rim); seen={start}; todo=[start]
    while todo:
        ns=rim[todo.pop()]-seen
        todo.extend(ns); seen.update(ns)
    assert seen==vs
    lost=defaultdict(set)
    for u,v in interior:
        lost[u].add(v); lost[v].add(u)
    T=baseT.copy()
    for v,q in lost.items(): T[v]=atom('T',N[v]-q)
    rr=allR & ~bits(R[t] for t in S if t in R)
    return rr,T

cases=[]
for P in patches():
    rr,tt=cutdata(P)
    cases.append((P,rr|bits(tt),1<<rr.bit_count()))
print("catalog",len(cases),"cuts;",len(H),"original eligible faces;",len(pred)-len(H),
      "distinct actual-neighborhood tests",flush=True)

def good(tag,q,c):
    a=len({c[v] for v in q})
    return a==3 if tag=='R' else a>=min(3,len(q))
def failures(c):
    return bits(i for i,(tag,q) in enumerate(pred) if not good(tag,q,c))

with Solver(name='g4') as sat:
    def X(v,k): return 1+4*v+k
    def gate(j): return 145+j
    for v in range(36):
        xs=[X(v,k) for k in range(4)]
        sat.add_clause(xs)
        for a,b in combinations(xs,2): sat.add_clause([-a,-b])
    sat.add_clause([X(0,0)])
    encoded=set()
    def solve(req):
        js=list(members(req))
        for j in js:
            if j in encoded: continue
            encoded.add(j)
            tag,q=pred[j]
            if tag=='R':
                for a,b in combinations(q,2):
                    for k in range(4): sat.add_clause([-gate(j),-X(a,k),-X(b,k)])
            elif q:
                for small in combinations(range(4),min(3,len(q))-1):
                    sat.add_clause([-gate(j)]+[X(v,k) for v in q for k in range(4) if k not in small])
        if not sat.solve(assumptions=[gate(j) for j in js]): return None
        m=set(sat.get_model())
        return tuple(next(k for k in range(4) if X(v,k) in m) for v in range(36))

    bank=[]; fail=[]; universal=[]; multi=[]
    hist=defaultdict(Counter); volume=Counter()
    for P,req,volumeP in cases:
        k=len(P)
        if not any((req&b)==0 for b in fail):
            c=solve(req|allR|base)
            if c is None: c=solve(req)
            if c is not None:
                b=failures(c)
                assert not (req&b)
                bank.append(c); fail.append(b)
            else:
                multi.append((P,req,volumeP))
                continue
        universal.append((P,req,volumeP))
        hist[k][1]+=1; volume[k]+=volumeP
    print("universal pass:",len(universal),"bank",len(bank),"remaining",len(multi),flush=True)

    # Compress the cross-cut certificate, independently recomputing its coverage.
    left=set(range(len(universal))); chosen=[]
    cover=[{i for i,(_,req,_) in enumerate(universal) if not (req&failures_c)} for failures_c in fail]
    while left:
        j=max(range(len(cover)),key=lambda j:len(left&cover[j]))
        gain=len(left&cover[j]); assert gain
        chosen.append((j,gain)); left-=cover[j]
    print("cross-cut certificate (colors on vertices 0..35, newly covered cuts):",flush=True)
    for j,gain in chosen:
        print(''.join(map(str,bank[j])),gain)
    print(flush=True)

    # If one witness cannot cover every mask, exhaust that cut with a separate mask solver.
    def selective(P):
        rr,tt=cutdata(P)
        hi=list(members(rr)); n=len(hi)
        ts=[pred[j][1] for j in hi]
        inc=[{i for i,t in enumerate(ts) if v in t} for v in range(36)]
        w=[i+1 for i in range(n)]
        u=[n+1+v for v in range(36)]
        num=0
        with Solver(name='g4') as out:
            for v in range(36):
                out.add_clause([u[v]]+[w[i] for i in sorted(inc[v])])
                for i in inc[v]: out.add_clause([-u[v],-w[i]])
            while out.solve():
                om=set(out.get_model())
                M={i for i,wi in enumerate(w) if wi in om} if num else set(range(n))
                mr=bits(hi[i] for i in M)
                mt=bits(tt[v] for v in range(36) if not (inc[v]&M))
                c=solve(rr|mt)
                if c is None: c=solve(mr|bits(tt))
                if c is None: c=solve(mr|mt)
                if c is None: return num,[ts[i] for i in sorted(M)]
                universe=rr|bits(tt)
                fixed=universe & ~failures(c)
                for j in list(members(universe^fixed)):
                    if fixed>>j&1: continue
                    d=solve(fixed|(1<<j))
                    if d is not None:
                        c=d; new=universe & ~failures(c)
                        assert (new&fixed)==fixed and new!=fixed
                        fixed=new
                badfaces={i for i,j in enumerate(hi) if not (fixed>>j&1)}
                ds={v for v,j in enumerate(tt) if not (fixed>>j&1)}
                assert M.isdisjoint(badfaces) and all(inc[v]&M for v in ds)
                F=[t for i,t in enumerate(B) if i not in P]
                ns=[set() for _ in range(36)]; col=list(c)
                for t in F:
                    for a,b in combinations(t,2): ns[a].add(b); ns[b].add(a)
                for i in sorted(M):
                    t=ts[i]; missing=set(range(4))-{c[v] for v in t}
                    assert len(missing)==1
                    for v in t: ns[v].add(len(ns))
                    ns.append(set(t)); col.append(missing.pop())
                assert all(len({col[w] for w in q})>=min(3,len(q)) for q in ns)
                out.add_clause([w[i] for i in sorted(badfaces)]+[u[v] for v in sorted(ds)])
                num+=1
        return num,None

    for P,req,volumeP in multi:
        num,bad=selective(P)
        if bad is not None:
            print("REJECTION: removed faces",[B[i] for i in P],"marked faces",bad,flush=True)
            break
        hist[len(P)][num]+=1; volume[len(P)]+=volumeP
    for k in sorted(hist):
        print("faces removed",k,"cuts by witness count",sorted(hist[k].items()),"masks certified",volume[k])
    print("total certified cut-mask pairs",sum(volume.values()),flush=True)
```
