```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic

# Audit the four-vertex dependency by choosing WINNING private witnesses.
# For vacancy i the cops occupy Q-i. A shift along a shortest path changes
# any vacancy to any other in one turn. Thus any winning root has a winning
# neighbor of every other private color. Mark ALL FOUR states from the start.
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def bm(it): return sum(1<<i for i in it)
def add(g,m): return tuple(s|(((m>>i)&1)<<len(g)) for i,s in enumerate(g))+(m,)
def pat(g,S): return bm(j for j,(u,v) in enumerate(C(S,2)) if g[u]>>v&1)
def mat(k,m):
    g=[0]*k
    for t,(i,j) in enumerate(C(range(k),2)):
        if m>>t&1: g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)
def p6(g):
    def go(p,av):
        if len(p)==6: return p
        u=p[-1]; rest=av&~(g[u]|1<<u)
        for v in bits(av&g[u]):
            h=go(p+(v,),rest)
            if h: return h
    return next((h for i in range(len(g)) if (h:=go((i,),((1<<len(g))-1)^(1<<i)))),None)
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
E=tuple(C(range(6),2))
def slots(es): return tuple(E.index(t) for t in es)
one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e=bm(slots(tuple(sorted(t)) for t in zip(p,p[1:])))
    one[proj(e,slots(C(range(5),2)))].add(proj(e,slots((i,5) for i in range(5))))
    h=proj(e,slots(C(range(4),2)))
    u,v=(proj(e,slots((i,j) for i in range(4))) for j in (4,5))
    two[e>>14&1][h][u].add(v)
@lru_cache(None)
def coord(n,j):
    k=1<<j
    return (((1<<(1<<n))-1)//((1<<k)+1))<<k
@lru_cache(maxsize=8000)
def cube(n,S,h):
    z=(1<<(1<<n))-1
    for i,s in enumerate(S): z &= coord(n,s) if h>>i&1 else ~coord(n,s)
    return z
Q=tuple(range(4)); V=[tuple(j for j in Q if j!=i) for i in Q]
def seed(q,w):
    g=mat(4,q); H=mat(4,w)
    for i in Q: g=add(g,(1<<i)|((H[i]&((1<<i)-1))<<4))
    return g
def classify(g,root,w,marks,par):
    n=len(g); low=(1<<n)-1
    cl=[s|1<<i for i,s in enumerate(g)]
    W=[sorted(r for c,r in marks if c==v) for v in V]
    def better(h,classes):
        for vs in product(*classes):
            if any(not h[vs[root]]>>u&1 for i,u in enumerate(vs) if i!=root): continue
            z=pat(h,vs)
            if (z.bit_count(),-z)>(w.bit_count(),-w): return True
        return False
    if better(g,W): return "higher winning star",None
    if par is None:
        kset=((1<<(1<<n))-1)&~cube(n,Q,0)
    else:
        z=bm(par); kset=z|(z<<(1<<(n-1)))
    for S in C(range(n),5):
        if par is not None and n-1 not in S: continue
        for h in one.get(pat(g,S),()): kset&=~cube(n,S,h)
    M=list(bits(kset)); F=(1<<len(M))-1
    see=[bm(j for j,m in enumerate(M) if m>>i&1) for i in range(n)]
    rel=[[F]*len(M) for _ in range(2)]
    for S in C(range(n),4):
        k=pat(g,S)
        if all(k not in d for d in two): continue
        groups=[F]
        for s in S: groups=[v&~see[s] for v in groups]+[v&see[s] for v in groups]
        for e in (0,1):
            for h,ks in two[e].get(k,{}).items():
                z=0
                for k1 in ks: z|=groups[k1]
                if z:
                    for j in bits(groups[h]): rel[e][j]&=~z
    comp=[a|b|1<<j for j,(a,b) in enumerate(zip(*rel))]
    adj=[s|(see[i]<<n) for i,s in enumerate(cl)]+[
        m|((y|1<<j)<<n) for j,(m,y) in enumerate(zip(M,rel[1]))]
    def cover(rows,src,target):
        acc=0
        for i in bits(src):
            acc|=rows[i]
            if acc&target==target: break
        return acc
    Cs=list(CR(range(n),3)); ix={c:i for i,c in enumerate(Cs)}
    moves=[{ix[tuple(sorted(dest))] for dest in product(*(bits(cl[i]) for i in c))} for c in Cs]
    assert all(ix[d] in moves[ix[c]] for c,d in product(V,repeat=2))
    masks=[low|(F<<n)]*len(Cs)
    for i,c in enumerate(V):
        cs=W.copy(); d=ix[c]; cache={}
        Wmask=bm(set(sum(W,[])))
        for j,m in enumerate(M):
            if m&15!=1<<i: continue
            s=m&Wmask
            if s not in cache:
                cs[i]=[n]; cache[s]=better(add(g,s),cs)
            if cache[s]: masks[d]&=~(1<<(n+j))
        for j in range(4,n):
            if g[j]&15==1<<i and j not in W[i]:
                cs[i]=[j]
                if better(g,cs): masks[d]&=~(1<<j)
    # If u and two named vertices dominate, the opening wins. Therefore
    # every type u covering all their named holes needs a NONneighbor in
    # at least one type that also misses these two named vertices.
    cond=[]
    for a,b in C(range(n),2):
        named=low&~(cl[a]|cl[b]); ap=F
        for j in bits(named): ap&=see[j]
        if ap: cond.append((ap,F&~(see[a]|see[b])))
    pool=F; must=set()
    marked_by=defaultdict(int)
    for c,r in marks: marked_by[ix[c]] |= 1<<r
    while True:
        old=pool
        for z in must:
            src=pool&z; tgt=pool&~z
            if not src: return "coexistence",None
            if tgt: pool &= ~tgt|cover(comp,src,tgt)
        for ap,z in cond:
            v=pool&ap
            if v: pool &= ~v|cover(rel[0],pool&z,v)
        if old!=pool: continue
        full=low|(pool<<n)
        T=[full&s&~(adj[i]|adj[j]|adj[k]) for s,(i,j,k) in zip(masks,Cs)]
        while all(T):
            if any(T[d]&s!=s for d,s in marked_by.items()): return "marked",None
            H={t:cover(adj,t,full) for t in set(T)}
            U=[]
            for v,ds in zip(T,moves):
                for i in ds:
                    v &= H[T[i]]
                    if not v: break
                U.append(v)
            if U==T: break
            T=U
        if not all(T): return "opening",None
        domains=set()
        for d,s in enumerate(T):
            if not s&marked_by.get(d,0): domains.add((d,s))
        for c,r in marks:
            for d in moves[ix[c]]:
                s=adj[r]&T[d]
                if not s: return "reply",None
                if not s&marked_by.get(d,0): domains.add((d,s))
        oldn=len(must)
        must.update(s>>n for _,s in domains if not s&low)
        if len(must)==oldn: break
    if not domains: return "unresolved",None
    # Prefer forced states even when the reply is an existing named vertex.
    d,s=min(domains,key=lambda ds:(ds[1].bit_count(),(ds[1]>>n).bit_count(),
                                    ds[0] not in [ix[v] for v in V],ds))
    opts=[(0,j) if j<n else (1,M[j-n]) for j in bits(s)]
    return "split",(Cs[d],opts,[M[j] for j in bits(pool)])

start=monotonic()
seeds=[]
for q,r in [(7,1),(15,0),(30,0),(31,0),(63,0)]:
    H=mat(4,q)
    aut=[p for p in permutations(Q) if p[r]==r and pat(H,p)==q]
    ws=[]
    for w in range(64):
        G=mat(4,w)
        if G[r].bit_count()!=3 or min(pat(G,p) for p in aut)!=w: continue
        if not p6(seed(q,w)):
            ws.append(w); seeds.append((q,r,w))
    print("root-star seeds",q,r,ws,flush=True)
total=Counter(); pending=[]
for q,r,w in seeds:
    h=Counter(); front=[]; t0=monotonic()
    def visit(g,marks,par,trail):
        if monotonic()-t0>9 or monotonic()-start>248 or len(g)>15 or sum(h.values())>350:
            front.append(trail); return
        st,data=classify(g,r,w,marks,par)
        h[st]+=1
        if st=="unresolved": front.append(trail)
        if data:
            c,opts,P=data
            for flag,z in opts:
                j=len(g) if flag else z
                assert (c,j) not in marks
                f=add(g,z) if flag else g
                if flag: assert not p6(f)
                visit(f,marks|{(c,j)},P if flag else None,trail+((c,flag,z),))
    visit(seed(q,w),{(V[i],4+i) for i in Q},None,())
    if front: pending.append((q,r,w,len(front),front[0]))
    total.update(h)
    print("audit",q,r,w,dict(h),"unresolved",len(front),"seconds",round(monotonic()-t0,2),flush=True)
print("four-vertex dependency",len(seeds),"seeds",dict(total),"incomplete",pending,"elapsed",round(monotonic()-start,1))
```
