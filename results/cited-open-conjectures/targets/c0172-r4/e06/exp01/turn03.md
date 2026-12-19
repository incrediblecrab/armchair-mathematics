```python
from itertools import product, permutations
from collections import defaultdict, Counter, deque
from functools import lru_cache
from time import monotonic
from hashlib import sha256

start = monotonic()
cache = lru_cache(None)
D4 = tuple(tuple((s+t*i)%4 for i in range(4)) for t in (1,-1) for s in range(4))
PER = tuple(permutations(range(4)))
IM = {p:tuple(sum(1<<p[j] for j in range(4) if m>>j&1) for m in range(16)) for p in PER}
sat = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
def bor(xs):
    a=0
    for x in xs: a |= x
    return a
@cache
def ren(c):
    inds=tuple(dict.fromkeys(c))
    return tuple(p for p in PER if all(p[x]==j for j,x in enumerate(inds)))
@cache
def norm(c,m):
    ps=ren(c)
    return tuple(ps[0][x] for x in c),min(tuple(IM[p][z] for z in m) for p in ps)
C=tuple(c for c in product(range(4),repeat=4) if c==tuple(ren(c)[0][x] for x in c))
def options(c,i):
    b=1<<c[i-1] | 1<<c[(i+1)%4]
    return tuple(m for m in range(1,16) if sat[m]==m and m&b==b)
opt={c:tuple(options(c,i) for i in range(4)) for c in C}
states=sorted({norm(c,m) for c in C for m in product(*opt[c])},
              key=lambda s:(sum(x.bit_count() for x in s[1]),s))
idx={s:i for i,s in enumerate(states)}
DOWN=[]
for c,m in states:
    opts=[tuple(z for z in o if z&v==z) for o,v in zip(opt[c],m)]
    DOWN.append(bor(1<<idx[norm(c,y)] for y in product(*opts)))
@cache
def maxima(X):
    a=[]
    while X:
        i=X.bit_length()-1
        a.append(i)
        X &= ~DOWN[i]
    return tuple(a)
@cache
def rs(i,k):
    c,m=states[i]; o=D4[k]
    return idx[norm(tuple(c[j] for j in o),tuple(m[j] for j in o))]
@cache
def rot(P,k):
    h,d,X=P; o=D4[k]
    hh=((h>>1)|((h&1)<<1)) if o[0]%2 else h
    return hh,tuple(d[j] for j in o),bor(DOWN[rs(i,k)] for i in maxima(X))
@cache
def canon(P):
    return min((rot(P,k),k) for k in range(8))
@cache
def ori(P):
    return tuple(sorted({rot(P,k):k for k in range(8)}.items()))
@cache
def acc(P):
    h,d,X=P
    return frozenset(states[i][0] for i in maxima(X)
                     if all(z.bit_count()>=v for z,v in zip(states[i][1],d)))
@cache
def groups(X):
    a=defaultdict(list)
    for i in maxima(X): a[states[i][0][:3]].append(i)
    return a
@cache
def align(t):
    return tuple(p for p in PER if all(p[x]==x for x in t))
@cache
def fuse(i,j,r):
    c,m=states[i]; f,n=states[j]
    Z=0
    for p in align(c[:3]):
        t=IM[p]
        if (m[1]|t[n[1]]).bit_count()<r: continue
        cc=(c[0],c[3],c[2],p[f[3]])
        ss=(sat[m[0]|t[n[0]]],m[3],sat[m[2]|t[n[2]]],t[n[3]])
        Z |= DOWN[idx[norm(cc,ss)]]
    return Z
def join(P,Q):
    h,d,X=P; k,e,Y=Q
    if h&k&1: return None
    r=min(3,d[1]+e[1]-2)
    dd=(min(3,d[0]+e[0]-1),d[3],min(3,d[2]+e[2]-1),e[3])
    L,R=groups(X),groups(Y)
    Z=bor(fuse(i,j,r) for t in L.keys()&R.keys() for i in L[t] for j in R[t])
    return (h|k)&1,dd,Z

def faces(ts): return tuple(sorted(tuple(sorted(t)) for t in ts))
def incid(F):
    E=defaultdict(list)
    for a,b,c in F:
        for x,y,z in ((a,b,c),(a,c,b),(b,c,a)): E[x,y].append(z)
    return E
def fcanon(F):
    E=incid(F)
    def code(o):
        lab={v:i for i,v in enumerate(o)}
        q=deque((o[i-1],o[i]) for i in range(4)); done=set()
        while q:
            u,v=q.popleft()
            for w in E[tuple(sorted((u,v)))]:
                t=tuple(sorted((u,v,w)))
                if t in done: continue
                done.add(t)
                if w not in lab: lab[w]=len(lab)
                q.extend(((u,w),(w,v)))
        assert len(done)==len(F)
        return faces(tuple(lab[x] for x in t) for t in F)
    return min(map(code,D4))
def corelevels(last):
    level={fcanon(((0,1,2),(0,2,3)))}
    for n in range(4,last+1):
        if n>4:
            seeds=set()
            for F in level:
                for t in F:
                    a,b,c=t
                    seeds.add(fcanon(faces([s for s in F if s!=t]+[(a,b,n-1),(a,c,n-1),(b,c,n-1)])))
            level=seeds
        todo=list(level)
        while todo:
            F=todo.pop(); E=incid(F)
            for (a,b),opp in E.items():
                if len(opp)!=2: continue
                c,d=opp
                if tuple(sorted((c,d))) in E: continue
                G=fcanon(faces([s for s in F if not(a in s and b in s)]+[(a,c,d),(b,c,d)]))
                if G not in level: level.add(G); todo.append(G)
        yield n,sorted(level)
def profiles(F,mark=True):
    n=max(map(max,F))+1; E=incid(F); N=[set() for _ in range(n)]
    for x,y in E: N[x].add(y); N[y].add(x)
    h=int((0,2) in E)+2*int((1,3) in E)
    fv=[sum(1<<v for v in t) for t in F]; size=1<<len(F) if mark else 1
    touched=[0]*size; val=[0]*size
    for s in range(1,size):
        bit=s&-s; touched[s]=touched[s^bit]|fv[bit.bit_length()-1]
    # Group equal effects before enumerating markings.
    for c in C:
        effects=set()
        for extra in product(range(4),repeat=n-4):
            col=c+extra
            masks=tuple(sat[bor(1<<col[w] for w in ns)] for ns in N)
            bad=sum(1<<v for v in range(4,n) if masks[v].bit_count()<min(3,len(N[v])))
            good=(sum(1<<i for i,(a,b,d) in enumerate(F) if len({col[a],col[b],col[d]})==3)
                  if mark else 0)
            effects.add((masks[:4],bad,good))
        for m,bad,s in effects:
            good=s
            while True:
                T=touched[s]
                if not bad&~T:
                    mm=tuple(15 if T>>v&1 else m[v] for v in range(4))
                    val[s] |= DOWN[idx[norm(c,mm)]]
                if not s: break
                s=(s-1)&good
    for s,X in enumerate(val):
        yield s,(h,tuple(min(3,len(N[v])+((touched[s]>>v)&1)) for v in range(4)),X)
def expand(F,s):
    L=[]; n=max(map(max,F))+1
    for i,(a,b,c) in enumerate(F):
        if s>>i&1: L.extend(((a,b,n),(a,c,n),(b,c,n))); n+=1
        else: L.append((a,b,c))
    return faces(L)
def oriented(F,k):
    p={v:i for i,v in enumerate(D4[k])}
    return faces(tuple(p.get(v,v) for v in t) for t in F)
def joined(A,B):
    n=max(map(max,A))+1; f=(0,4,2,1); g=(0,4,2,3)
    return faces([tuple(f[x] if x<4 else x+1 for x in t) for t in A]+
                 [tuple(g[x] if x<4 else x+n-3 for x in t) for t in B])
recipes={}
def rebuild(P):
    r=recipes[P]
    if len(r)==4:
        _,F,s,k=r
        return oriented(expand(F,s),k)
    A,ka,B,kb,k=r
    return oriented(joined(oriented(rebuild(A),ka),oriented(rebuild(B),kb)),k)
def certify_if_bad(P):
    if acc(P): return
    from pysat.solvers import Solver
    from itertools import combinations
    import networkx as nx
    F=rebuild(P); E=incid(F); n=max(map(max,F))+1
    boundary={(0,1),(1,2),(2,3),(0,3)}
    assert len(set(F))==len(F) and all(len(set(t))==3 for t in F)
    assert all(len(z)==(1 if e in boundary else 2) for e,z in E.items()) and boundary<=E.keys()
    G=nx.Graph(); G.add_edges_from(E)
    assert len(G)==n and nx.is_connected(G) and n-len(E)+len(F)==1
    # Certify a disk as a connected triangulated surface with one boundary and chi=1.
    for v in G:
        L=nx.Graph()
        L.add_edges_from(tuple(x for x in t if x!=v) for t in F if v in t)
        assert nx.is_connected(L)
        deg=sorted(dict(L.degree()).values())
        assert deg==([1,1]+[2]*(len(L)-2) if v<4 else [2]*len(L))
    clauses=[]
    def var(v,c): return 4*v+c+1
    for v in G:
        clauses.append([var(v,c) for c in range(4)])
        clauses.extend([-var(v,a),-var(v,b)] for a,b in combinations(range(4),2))
        r=min(G.degree[v],3)
        for omit in combinations(range(4),r-1):
            clauses.append([var(w,c) for w in G[v] for c in range(4) if c not in omit])
    with Solver(bootstrap_with=clauses) as so: answer=so.solve()
    print("CANDIDATE n, faces, CNF clauses, SAT",n,F,len(clauses),answer,flush=True)
    assert not answer
    raise SystemExit

def basis(ps):
    kept=[]; buckets=defaultdict(list)
    for P in sorted(ps,key=lambda p:(p[2].bit_count(),len(acc(p)),p)):
        h,d,X=P
        if any(Y&X==Y for Y in buckets[h,d]): continue
        kept.append(P)
        for (k,e,Y),_ in ori(P): buckets[k,e].append(Y)
    return kept
def compute_closure(seeds):
    B=basis(seeds); used=set(); rnd=legal=reject=0
    print("initial minimal",len(B),flush=True)
    while True:
        rnd+=1; generated=set(); l=r=0
        for u,P in enumerate(B):
            for Q in B[:u+1]:
                pair=(min(P,Q),max(P,Q))
                if pair in used: continue
                used.add(pair)
                for A,ka in ori(P):
                    for Cc,kb in ori(Q):
                        J=join(A,Cc)
                        if J is None: r+=1; continue
                        l+=1; K,k=canon(J)
                        if K not in recipes: recipes[K]=(P,ka,Q,kb,k)
                        certify_if_bad(K)
                        generated.add(K)
        N=basis(set(B)|generated)
        legal+=l; reject+=r
        print("round, legal, rejects, distinct outputs, next basis, new minimal",
              rnd,l,r,len(generated),len(N),len(set(N)-set(B)),flush=True)
        if set(N)==set(B): break
        B=N
    # Independent end condition, not relying on the used-pair optimization.
    buckets=defaultdict(set)
    for P in B:
        for (h,d,X),_ in ori(P): buckets[h,d].add(X)
    def covered(P):
        h,d,X=P
        return any(Y&X==Y for Y in buckets[h,d])
    assert all(covered(P) for P in seeds)
    ll=rr=0
    for u,P in enumerate(B):
        for Q in B[:u+1]:
            for A,_ in ori(P):
                for D,_ in ori(Q):
                    J=join(A,D)
                    if J is None: rr+=1
                    else: assert covered(J); ll+=1
    print("cumulative pairs/legal/reject; final recheck legal/reject",len(used),legal,reject,ll,rr)
    print("basis size and accepting-pattern histogram",len(B),sorted(Counter(map(lambda p:len(acc(p)),B)).items()))
    print("basis hist (diagonal?,number degree-2,downset size,accepting patterns)",
          sorted(Counter((bool(h),d.count(2),X.bit_count(),len(acc((h,d,X)))) for h,d,X in B).items()))
    print("seed-generated join recipes",sum(len(v)==5 for v in recipes.values()),
          "largest final basis representative",max(max(map(max,rebuild(P)))+1 for P in B))
    print("basis SHA256",sha256(repr(sorted(B)).encode("ascii")).hexdigest(),flush=True)
    return B

print("state orbits",len(states),flush=True)
for n,cores in corelevels(7):
    number=0
    for F in cores:
        for s,P in profiles(F):
            K,k=canon(P)
            rec=(n+s.bit_count(),F,s,k)
            if K not in recipes or rec<recipes[K]: recipes[K]=rec
            certify_if_bad(K); number+=1
    print("order/cores/marked inputs/cumulative profiles",n,len(cores),number,len(recipes),flush=True)
seeds=set(recipes)
small=sorted(P for P in seeds if recipes[P][0]<=5)
checks=0
for P in small:
    for Q in small:
        for ka,kb in ((0,0),(1,0),(0,3),(4,1)):
            J=join(rot(P,ka),rot(Q,kb))
            if J is None: continue
            F=joined(oriented(rebuild(P),ka),oriented(rebuild(Q),kb))
            assert next(profiles(F,False))[1]==J
            checks+=1
print("independent direct-profile checks",checks,flush=True)
B=compute_closure(seeds)
print("elapsed",round(monotonic()-start,2),flush=True)
```
