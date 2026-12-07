```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic

# Audit the smaller-biclique prerequisite used in the 3+3 elimination.
# Enumerate Q itself up to ALL permutations, so alternate shore partitions
# do not need a separate case. No previous seed lists or terminal domination
# claims are used. A cutoff below is not a closed branch.
def bits(s):
    while s:
        v=s&-s
        yield v.bit_length()-1
        s^=v
def bm(it): return sum(1<<i for i in it)
def add(g,m): return tuple(v|(((m>>i)&1)<<len(g)) for i,v in enumerate(g))+(m,)
@lru_cache(None)
def E(k): return tuple(C(range(k),2))
def pat(g,S): return bm(j for j,(u,v) in enumerate(C(S,2)) if g[u]>>v&1)
def frommask(k,m):
    g=[0]*k
    for t,(i,j) in enumerate(E(k)):
        if m>>t&1: g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)
def comps(g,S):
    s=bm(S); cs=[]
    while s:
        v=s&-s
        while True:
            z=v
            for i in bits(v): z|=s&~g[i]
            if z==v: break
            v=z
        cs.append(v); s^=v
    return cs
def p6(g):
    def go(u,av,k):
        if k==6: return True
        rest=av&~(g[u]|1<<u)
        return any(go(v,rest,k+1) for v in bits(av&g[u]))
    return any(go(i,((1<<len(g))-1)^(1<<i),1) for i in range(len(g)))
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
def slots(es): return tuple(E(6).index(e) for e in es)
one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e=bm(slots(tuple(sorted(t)) for t in zip(p,p[1:])))
    one[proj(e,slots(E(5)))].add(proj(e,slots((i,5) for i in range(5))))
    h=proj(e,slots(E(4)))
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
def relabel(m,idx): return bm(idx[i] for i in bits(m))
def seedlist(d):
    pp=list(permutations(range(d)))
    ee=E(d)
    maps=[[ee.index(tuple(sorted((p[i],p[j])))) for i,j in ee] for p in pp]
    unseen=set(range(1<<len(ee))); ans=[]
    while unseen:
        q=min(unseen); orb={relabel(q,ix) for ix in maps}; unseen-=orb
        Q=frommask(d,q); S=tuple(range(d))
        if len(comps(Q,S))==1: continue
        I=tuple(i for i in S if d==4 or len(comps(Q,tuple(j for j in S if j!=i)))>1)
        f=len(I); autos=[]
        for p,ix in zip(pp,maps):
            if relabel(q,ix)==q:
                a=[I.index(p[i]) for i in I]
                autos.append([E(f).index(tuple(sorted((a[i],a[j])))) for i,j in E(f)])
        todo=set(range(1<<len(E(f))))
        while todo:
            w=min(todo); todo-={relabel(w,a) for a in autos}
            g=Q; W=frommask(f,w)
            for k,i in enumerate(I): g=add(g,(1<<i)|((W[k]&((1<<k)-1))<<d))
            if not p6(g): ans.append((d,q,I,w,g))
    return ans

def inspect(d,I,w,g,P,marks):
    n=len(g); qmask=(1<<d)-1; low=(1<<n)-1
    def color(m):
        q=m&qmask
        return q.bit_length()-1 if q.bit_count()==1 else -1
    cls=[[i for i in range(d,n) if color(g[i])==q] for q in I]
    def better(h,cs):
        for vs in product(*cs):
            e=pat(h,vs)
            if (e.bit_count(),-e)>(w.bit_count(),-w): return True
        return False
    if better(g,cls): return "witness",None
    if P is None: allowed=((1<<(1<<n))-1)&~cube(n,tuple(range(d)),0)
    else:
        z=bm(P); allowed=z|(z<<(1<<(n-1)))
    for S in C(range(n),5):
        if P is not None and n-1 not in S: continue
        for h in one.get(pat(g,S),()): allowed&=~cube(n,S,h)
    M=[]
    for m in bits(allowed):
        q=color(m)
        if q in I:
            cs=cls.copy(); cs[I.index(q)]=[n]
            if better(add(g,m),cs): continue
        M.append(m)
    L=len(M); F=(1<<L)-1
    cl=[v|1<<i for i,v in enumerate(g)]
    see=[bm(j for j,m in enumerate(M) if m>>i&1) for i in range(n)]
    rel=[[F]*L for _ in range(2)]
    for S in C(range(n),4):
        typ=pat(g,S)
        if all(typ not in h for h in two): continue
        groups=[F]
        for s in S: groups=[z&~see[s] for z in groups]+[z&see[s] for z in groups]
        for e in (0,1):
            for h,ks in two[e].get(typ,{}).items():
                z=0
                for k in ks: z|=groups[k]
                if z:
                    for j in bits(groups[h]): rel[e][j]&=~z
    private=defaultdict(list); needed=bm(sum(cls,[]))
    for j,m in enumerate(M):
        q=color(m)
        if q in I: private[I.index(q),m&needed].append(j)
    pg=[(i,m,js,bm(js)) for (i,m),js in private.items()]
    for a,(i,m,js,J) in enumerate(pg):
        for k,v,ks,K in pg[:a]:
            if i==k: continue
            cs=cls.copy(); cs[i]=[n]; cs[k]=[n+1]
            for link in (0,1):
                if any(rel[link][j]&K for j in js) and better(add(add(g,m),v|(link<<n)),cs):
                    for j in js: rel[link][j]&=~K
                    for j in ks: rel[link][j]&=~J
    comp=[a|b|1<<j for j,(a,b) in enumerate(zip(*rel))]
    adj=[s|(see[i]<<n) for i,s in enumerate(cl)]+[
        m|((y|1<<j)<<n) for j,(m,y) in enumerate(zip(M,rel[1]))]
    def covers(rows,v,target):
        z=0
        for i in bits(v):
            z|=rows[i]
            if z&target==target: break
        return z
    def sees(s):
        v=F
        for i in bits(s): v&=see[i]
        return v
    must={}; cond=set()
    for k in range(2,d):
        for S in C(range(n),k):
            a=low; v=F
            for i in S: a&=~cl[i]; v&=~see[i]
            cs=comps(g,S)
            if k>=3 and not a and (k==3 or len(cs)>1): must[v]=None
            if k+1<d:
                ap=sees(a)
                if k!=2:
                    h=0
                    for c in cs: h|=sees(c)
                    ap&=h
                if ap: cond.add((ap,v))
    Cs=list(CR(range(n),3)); ix={c:i for i,c in enumerate(Cs)}
    moves=[{ix[tuple(sorted(dest))] for dest in product(*(bits(cl[i]) for i in c))} for c in Cs]
    pool=F
    while True:
        old=pool
        for z in must:
            src=pool&z; tgt=pool&~z
            if not src: return "obligation",None
            if tgt: pool &= ~tgt|covers(comp,src,tgt)
        for ap,z in cond:
            tgt=ap&pool
            if tgt: pool &= ~tgt|covers(rel[0],z&pool,tgt)
        if pool!=old: continue
        full=low|(pool<<n); T=[full&~(adj[i]|adj[j]|adj[k]) for i,j,k in Cs]
        while all(T):
            if any(not(T[ix[c]]>>r&1) for c,r in marks): return "marked",None
            H={t:covers(adj,t,full) for t in set(T)}
            U=[]
            for v,ds in zip(T,moves):
                for i in ds:
                    v &= H[T[i]]
                    if not v: break
                U.append(v)
            if U==T: break
            T=U
        if not all(T): return "opening",None
        oldn=len(must)
        for c,s in zip(Cs,T):
            if not s&low: must[s>>n]=c
        for c,r in marks:
            for i in moves[ix[c]]:
                s=adj[r]&T[i]
                if not s: return "reply",None
                if not s&low: must[s>>n]=Cs[i]
        if oldn==len(must): break
    # A mark means the new named vertex was an actual WINNING reply, not
    # merely that a vertex existed. Never combine marks of different witnesses.
    choices=[((s&pool).bit_count(),c is None,s&pool,c) for s,c in must.items()]
    if choices:
        _,_,z,c=min(choices,key=lambda x:x[:3])
        return "split",([M[i] for i in bits(z)],c,[M[i] for i in bits(pool)])
    return "unresolved",None

start=monotonic()
for d in (4,5):
    cases=seedlist(d)
    groups=Counter(q for _,q,*_ in cases)
    print("order",d,"independent P6-free private seeds by canonical Q mask",sorted(groups.items()),flush=True)
    failures=[]; total=Counter(); byq=defaultdict(Counter)
    for _,q,I,w,g in cases:
        h=Counter(); stopped=[]; t0=monotonic()
        def search(g,P,marks,branch):
            if len(g)>15 or sum(h.values())>=150 or monotonic()-t0>9 or monotonic()-start>250:
                stopped.append((branch,"limit")); return
            status,data=inspect(d,I,w,g,P,marks)
            h[status]+=1
            if status=="unresolved":
                stopped.append((branch,status))
            if status=="split":
                ms,c,pool=data
                for m in ms:
                    f=add(g,m)
                    assert not p6(f)
                    search(f,pool,marks+((c,len(g)),) if c is not None else marks,branch+(m,))
        search(g,None,(),())
        total.update(h)
        byq[q]["incomplete" if stopped else "closed"]+=1
        if stopped: failures.append((q,I,w,len(stopped),stopped[0]))
    print("order",d,"nodes",dict(total),"by Q mask",[(q,dict(h)) for q,h in byq.items()],
          "unresolved seeds",failures[:40],"total unresolved",len(failures),
          "seconds",round(monotonic()-start,1),flush=True)
    if failures: break
```
