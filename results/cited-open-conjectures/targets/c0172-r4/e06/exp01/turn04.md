```python
from itertools import product, permutations, combinations
from functools import lru_cache, reduce
from operator import or_, and_
from collections import Counter, defaultdict, deque
from time import monotonic

clock = monotonic()
cache = lru_cache(None)
D = tuple(tuple((s+t*i)%4 for i in range(4)) for t in (1,-1) for s in range(4))
per = tuple(permutations(range(4)))
im = {p:tuple(sum(1<<p[j] for j in range(4) if x>>j&1) for x in range(16)) for p in per}
cap = tuple(15 if x.bit_count()>=3 else x for x in range(16))
def OR(it): return reduce(or_,it,0)
@cache
def rename(c):
    a=tuple(dict.fromkeys(c))
    return tuple(p for p in per if all(p[v]==i for i,v in enumerate(a)))
@cache
def norm(c,m):
    ps=rename(c)
    return tuple(ps[0][x] for x in c),min(tuple(im[p][v] for v in m) for p in ps)
C=[c for c in product(range(4),repeat=4) if c==tuple(rename(c)[0][x] for x in c)]
def opts(c,i):
    b=1<<c[i-1] | 1<<c[(i+1)%4]
    return [v for v in range(1,16) if v&b==b and cap[v]==v]
opt={c:[opts(c,i) for i in range(4)] for c in C}
S=sorted({norm(c,m) for c in C for m in product(*opt[c])},
         key=lambda cm:(sum(v.bit_count() for v in cm[1]),cm))
ix={s:i for i,s in enumerate(S)}
down=[OR(1<<ix[norm(c,x)] for x in product(*([z for z in o if z&v==z] for o,v in zip(opt[c],m)))) for c,m in S]
@cache
def mx(X):
    a=[]
    while X:
        i=X.bit_length()-1; a.append(i); X &= ~down[i]
    return tuple(a)
@cache
def rs(i,k):
    c,m=S[i]; o=D[k]
    return ix[norm(tuple(c[j] for j in o),tuple(m[j] for j in o))]
@cache
def rot(P,k):
    h,d,X=P; o=D[k]
    return ((h>>1)|((h&1)<<1) if o[0]%2 else h),tuple(d[j] for j in o),OR(down[rs(i,k)] for i in mx(X))
@cache
def can(P): return min((rot(P,k),k) for k in range(8))
@cache
def ori(P): return tuple({rot(P,k):k for k in range(8)}.items())
@cache
def acc(P):
    return frozenset(S[i][0] for i in mx(P[2]) if all(x.bit_count()>=v for x,v in zip(S[i][1],P[1])))
@cache
def groups(X):
    g=defaultdict(list)
    for i in mx(X): g[S[i][0][:3]].append(i)
    return g
@cache
def align(t): return [im[p] for p in per if all(p[x]==x for x in t)]
@cache
def fuse(i,j,r):
    c,m=S[i]; f,n=S[j]; X=0
    for t in align(c[:3]):
        if (m[1]|t[n[1]]).bit_count()<r: continue
        cc=(c[0],c[3],c[2],t[1<<f[3]].bit_length()-1)
        mm=(cap[m[0]|t[n[0]]],m[3],cap[m[2]|t[n[2]]],t[n[3]])
        X |= down[ix[norm(cc,mm)]]
    return X
def join(P,Q):
    h,d,X=P; k,e,Y=Q
    if h&k&1: return None
    r=min(3,d[1]+e[1]-2)
    dd=(min(3,d[0]+e[0]-1),d[3],min(3,d[2]+e[2]-1),e[3])
    L,R=groups(X),groups(Y)
    return (h|k)&1,dd,OR(fuse(i,j,r) for t in L.keys()&R.keys() for i in L[t] for j in R[t])

def faces(ts): return tuple(sorted(tuple(sorted(t)) for t in ts))
def incid(F):
    E=defaultdict(list)
    for a,b,c in F:
        for x,y,z in ((a,b,c),(a,c,b),(b,c,a)): E[x,y].append(z)
    return E
def fcanon(F):
    E=incid(F)
    def code(o):
        lab={v:i for i,v in enumerate(o)}; done=set()
        q=deque((o[i-1],o[i]) for i in range(4))
        while q:
            u,v=q.popleft()
            for w in E[min(u,v),max(u,v)]:
                t=tuple(sorted((u,v,w)))
                if t in done: continue
                done.add(t)
                if w not in lab: lab[w]=len(lab)
                q.extend(((u,w),(w,v)))
        return faces(tuple(lab[x] for x in t) for t in F)
    return min(map(code,D))
def nextcores(level,n):
    # Split off a fresh interior vertex from a nonempty interval of the link.
    nxt=set()
    for F in level:
        for v in range(n-1):
            adj=defaultdict(list)
            for t in F:
                if v not in t: continue
                x,y=(a for a in t if a!=v); adj[x].append(y); adj[y].append(x)
            ends=[i for i,x in adj.items() if len(x)==1]
            assert len(ends)==(2 if v<4 else 0)
            seq=[min(ends or adj)]
            while len(seq)<len(adj):
                seq.append(next(w for w in adj[seq[-1]] if w not in seq))
            l=len(seq)
            for a in range(l):
                for h in range(1,l-a if ends else l):
                    b=(a+h)%l
                    old={tuple(sorted((v,seq[i%l],seq[(i+1)%l]))) for i in range(a,a+h)}
                    F1=[t for t in F if t not in old]+[tuple(n-1 if x==v else x for x in t) for t in old]
                    F1.extend(((v,seq[a],n-1),(v,seq[b],n-1)))
                    nxt.add(fcanon(faces(F1)))
    return sorted(nxt)
def expand(F,s):
    A=[]; n=max(map(max,F))+1
    for i,(a,b,c) in enumerate(F):
        if s>>i&1: A.extend(((a,b,n),(a,c,n),(b,c,n))); n+=1
        else: A.append((a,b,c))
    return faces(A)
def orient(F,k):
    p={v:i for i,v in enumerate(D[k])}
    return faces(tuple(p.get(x,x) for x in t) for t in F)
def joined(A,B):
    n=max(map(max,A))+1; f=(0,4,2,1); g=(0,4,2,3)
    return faces([tuple(f[x] if x<4 else x+1 for x in t) for t in A]+
                 [tuple(g[x] if x<4 else x+n-3 for x in t) for t in B])

# Exhaustive interior assignments as bits, grouped by the four boundary colors.
@cache
def palette(n,c):
    K=4**(n-4); ALL=(1<<K)-1
    A=[tuple(ALL if x==z else 0 for z in range(4)) for x in c]
    for j in range(n-4):
        stride=4**j
        a=((1<<stride)-1)*(ALL//((1<<(4*stride))-1))
        A.append(tuple(a<<(z*stride) for z in range(4)))
    return A,ALL
@cache
def properedge(n,c,a,b):
    A,ALL=palette(n,c)
    return ALL ^ OR(x&y for x,y in zip(A[a],A[b]))
@cache
def neigh(n,c,ns):
    A,ALL=palette(n,c)
    m=[OR(A[v][z] for v in ns) for z in range(4)]
    sat3=reduce(and_,(a|b for a,b in combinations(m,2)),ALL)
    parts=[]
    uns=ALL^sat3
    for z in range(1,16):
        if z.bit_count()>2: continue
        val=uns
        for j in range(4):
            val &= m[j] if z>>j&1 else ALL^m[j]
        if val: parts.append((z,val))
    if sat3: parts.append((15,sat3))
    ok=OR(bits for z,bits in parts if z.bit_count()>=min(3,len(ns)))
    return parts,ok
def seed_profiles(F):
    n=max(map(max,F))+1; E=incid(F); N=[set() for _ in range(n)]
    for x,y in E: N[x].add(y); N[y].add(x)
    N=list(map(lambda s:tuple(sorted(s)),N))
    h=int((0,2) in E)+2*int((1,3) in E)
    fv=[sum(1<<v for v in t) for t in F]
    # Only the largest marking for each EXACT touched set is needed.
    cand=[]
    for T in range(1<<n):
        inds=tuple(i for i,v in enumerate(fv) if v&T==v)
        if OR(fv[i] for i in inds)!=T: continue
        cand.append((T,inds,tuple(v for v in range(4,n) if not T>>v&1)))
    X=[0]*len(cand)
    for c in C:
        _,ALL=palette(n,c)
        parts,ok=zip(*(neigh(n,c,ns) for ns in N))
        good=[properedge(n,c,a,b)&properedge(n,c,b,d)&properedge(n,c,a,d) for a,b,d in F]
        partitions={}
        for j,(T,inds,untouched) in enumerate(cand):
            val=ALL
            for i in inds:
                val &= good[i]
                if not val: break
            if not val: continue
            for v in untouched: val &= ok[v]
            if not val: continue
            t=T&15
            if t not in partitions:
                combos=[((15,ALL),) if t>>v&1 else parts[v] for v in range(4)]
                pp=defaultdict(int)
                for q in product(*combos):
                    live=q[0][1]&q[1][1]&q[2][1]&q[3][1]
                    if live: pp[ix[norm(c,tuple(z for z,b in q))]] |= live
                partitions[t]=tuple(sorted(pp.items(),reverse=True))
            seen=0
            for i,bits in partitions[t]:
                if not (seen>>i&1) and val&bits: seen |= down[i]
            X[j] |= seen
    for (T,inds,_),Y in zip(cand,X):
        yield sum(1<<i for i in inds),(h,tuple(min(3,len(N[v])+((T>>v)&1)) for v in range(4)),Y)

def basis(ps):
    kept=[]; buckets=defaultdict(list)
    for P in sorted(ps,key=lambda p:(p[2].bit_count(),len(acc(p)),p)):
        h,d,X=P
        if any(Y&X==Y for Y in buckets[h,d]): continue
        kept.append(P)
        for (k,e,Y),_ in ori(P): buckets[k,e].append(Y)
    return kept
rec={}; seedset=set()
def rebuild(P):
    typ,*r=rec[P]
    if typ=="s":
        F,s,k=r
        return orient(expand(F,s),k)
    A,ka,B,kb,k=r
    return orient(joined(orient(rebuild(A),ka),orient(rebuild(B),kb)),k)
def certify(P):
    if acc(P): return
    from pysat.solvers import Solver
    import networkx as nx
    F=rebuild(P); E=incid(F); n=max(map(max,F))+1; G=nx.Graph(); G.add_edges_from(E)
    bound={(0,1),(1,2),(2,3),(0,3)}
    assert len(set(F))==len(F) and all(len(set(t))==3 for t in F)
    assert bound<=E.keys() and all(len(z)==(1 if e in bound else 2) for e,z in E.items())
    assert nx.is_connected(G) and len(G)==n and n-len(E)+len(F)==1
    for v in G:
        L=nx.Graph(); L.add_edges_from(tuple(x for x in t if x!=v) for t in F if v in t)
        assert nx.is_connected(L)
        assert sorted(dict(L.degree()).values())==([1,1]+[2]*(len(L)-2) if v<4 else [2]*len(L))
    cnf=[]
    for v in G:
        cnf.append([4*v+c+1 for c in range(4)])
        cnf.extend([-(4*v+a+1),-(4*v+b+1)] for a,b in combinations(range(4),2))
        for omit in combinations(range(4),min(3,len(G[v]))-1):
            cnf.append([4*w+c+1 for w in G[v] for c in range(4) if c not in omit])
    with Solver(bootstrap_with=cnf) as so: answer=so.solve()
    print("CANDIDATE bounded faces; n,edges,clauses,SAT",F,n,len(E),len(cnf),answer,flush=True)
    assert not answer
    raise SystemExit
def closure():
    B=basis(seedset); used=set(); log=[]
    while True:
        gen=set(); l=r=0
        for u,P in enumerate(B):
            for Q in B[:u+1]:
                pair=(min(P,Q),max(P,Q))
                if pair in used: continue
                used.add(pair)
                for A,ka in ori(P):
                    for H,kb in ori(Q):
                        J=join(A,H)
                        if J is None: r+=1; continue
                        l+=1; K,k=can(J)
                        rec.setdefault(K,("j",P,ka,Q,kb,k)); certify(K); gen.add(K)
        N=basis(set(B)|gen)
        log.append((len(B),l,r,len(gen),len(set(N)-set(B))))
        if set(N)==set(B): break
        B=N
    buckets=defaultdict(set)
    for P in B:
        for (h,d,Y),_ in ori(P): buckets[h,d].add(Y)
    def covered(p):
        h,d,X=p
        return any(Y&X==Y for Y in buckets[h,d])
    assert all(covered(P) for P in seedset)
    l=r=0
    for u,P in enumerate(B):
        for Q in B[:u+1]:
            for A,_ in ori(P):
                for H,_ in ori(Q):
                    J=join(A,H)
                    if J is None: r+=1
                    else: assert covered(J); l+=1
    print("closure rounds (basis,legal,reject,outputs,new minimal)",log,
          "final recheck",l,r,"accept histogram",sorted(Counter(len(acc(P)) for P in B).items()),flush=True)
    return B

# Small positive example of total incompatibility if both children must pass locally.
base=faces([(0,1,3),(1,2,3)])
wheel=joined(base,base)
def valid(F):
    E=incid(F); n=max(map(max,F))+1
    ns=[{w for e in E if v in e for w in e if w!=v} for v in range(n)]
    return [c for c in product(range(4),repeat=n) if all(len({c[w] for w in N})>=min(3,len(N)) for N in ns)]
child=set(valid(base)); W=valid(wheel)
print("four-rim wheel child,whole,both-children-valid,first witness",
      len(child),len(W),sum(tuple(c[i] for i in (0,4,2,1)) in child and
                           tuple(c[i] for i in (0,4,2,3)) in child for c in W),W[0],flush=True)

level=[fcanon(base)]
total=allmarks=checks=0
for n in range(4,11):
    if n>4: level=nextcores(level,n)
    cnt=0
    for F in level:
        for s,P in seed_profiles(F):
            K,k=can(P); rec.setdefault(K,("s",F,s,k)); certify(K)
            seedset.add(K); cnt+=1
            if n<=5:
                # Independent labeled enumeration of the expanded face list; compare all
                # accepting color patterns, not just existence.
                A=expand(F,s)
                live={norm(c[:4],(15,)*4)[0] for c in valid(A)}
                assert live==acc(P)
                checks+=1
    total+=cnt; allmarks+=len(level)*(1<<len(level[0]))
    print("n,cores,maximal-mark profiles tested,all markings by core,cumulative distinct,sec",
          n,len(level),cnt,len(level)*(1<<len(level[0])),len(seedset),round(monotonic()-clock,2),flush=True)
    if n>=7: B=closure()
    if n>=9 and monotonic()-clock>35: break
print("TOTAL maximal markings,all markings,independent checks",total,allmarks,checks,
      "final basis sizes (downstates,accept patterns)",[(p[2].bit_count(),len(acc(p))) for p in B],flush=True)
```
