```python
from itertools import combinations as C, combinations_with_replacement as R, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def bm(it): return sum(1<<i for i in it)
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
def pat(g,S): return bm(i for i,(u,v) in enumerate(C(S,2)) if g[u]>>v&1)
def add(g,m): return tuple(v|((m>>i&1)<<len(g)) for i,v in enumerate(g))+(m,)
def col(m):
    q=m&63
    return q.bit_length()-1 if q.bit_count()==1 else -1
E=list(C(range(6),2))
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
def seed(a,b,w):
    g=[0]*12
    for i,j in (list(product(range(3),range(3,6)))+[(i,i+6) for i in range(6)]+
                [(h+i,h+j) for h,k in ((0,a),(3,b)) for t,(i,j) in enumerate(C(range(3),2)) if k>>t&1]+
                [(6+i,6+j) for t,(i,j) in enumerate(E) if w>>t&1]):
        g[i]|=1<<j; g[j]|=1<<i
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

# Recheck ALL simultaneous private-witness substitutions involving the named
# vertices and zero, one, or two unnamed vertices. For the clique shore case
# also permit all of S6 as relabelings, since every balanced split is legal.
# Simultaneously optimize the chosen witnesses against (Q-only) marked states.
def analyze(g,w,marked,rankmarks,parent=None):
    n=len(g); low=(1<<n)-1
    def score(mask,vs,h):
        return (mask.bit_count(),-mask)+tuple(z for r in rankmarks for z in
            (int(r in vs),bm(i for i,v in enumerate(vs) if h[v]>>r&1)))
    orig=tuple(range(6,12))
    best=score(w,orig,g)
    classes=[[v for v in range(6,n) if col(g[v])==i] for i in range(6)]
    def improves(h,vs):
        z=bm(t for t,(i,j) in enumerate(E) if h[vs[i]]>>vs[j]&1)
        return score(z,vs,h)>best
    if any(improves(g,vs) for vs in product(*classes)): return "witness",None
    if parent is None:
        kset=((1<<(1<<n))-1)&~cube(n,tuple(range(6)),0)
    else:
        z=bm(parent)
        kset=z|(z<<(1<<(n-1)))
    for S in C(range(n),5):
        if parent is not None and n-1 not in S: continue
        for h in one.get(pat(g,S),()): kset&=~cube(n,S,h)
    M=[]; colors=[]
    for m in bits(kset):
        i=col(m)
        if i>=0:
            c=classes.copy(); c[i]=[n]; h=add(g,m)
            if any(improves(h,t) for t in product(*c)): continue
        M.append(m); colors.append(i)
    l=len(M); allm=(1<<l)-1
    cl=[v|1<<i for i,v in enumerate(g)]
    see=[bm(j for j,m in enumerate(M) if m>>i&1) for i in range(n)]
    rel=[[allm]*l for _ in range(2)]
    for S in C(range(n),4):
        t=pat(g,S)
        if all(t not in d for d in two): continue
        groups=[allm]
        for s in S: groups=[v&~see[s] for v in groups]+[v&see[s] for v in groups]
        for e in (0,1):
            for h,hs in two[e].get(t,{}).items():
                if not groups[h]: continue
                bad=0
                for k in hs: bad|=groups[k]
                if bad:
                    keep=~bad
                    for j in bits(groups[h]): rel[e][j]&=keep
    # Cache private comparisons by the relevant information only: exact
    # neighborhood on other private choices and the rank-mark vertices.
    needed=bm(set(sum(classes,[]))|set(rankmarks))
    groups=defaultdict(list)
    for j,(m,i) in enumerate(zip(M,colors)):
        if i>=0: groups[i,m&needed].append(j)
    pg=[(i,m,js,bm(js)) for (i,m),js in groups.items()]
    for u,(i,m,js,msk) in enumerate(pg):
        for k,t,ks,tsk in pg[:u]:
            if i==k: continue
            c=classes.copy(); c[i]=[n]; c[k]=[n+1]
            for link in (0,1):
                if not any(rel[link][j]&tsk for j in js): continue
                h=add(add(g,m),t|(link<<n))
                if any(improves(h,vs) for vs in product(*c)):
                    for j in js: rel[link][j]&=~tsk
                    for j in ks: rel[link][j]&=~msk
    comp=[x|y|1<<j for j,(x,y) in enumerate(zip(*rel))]
    adj=[s|(see[i]<<n) for i,s in enumerate(cl)]+[
        m|((s|1<<j)<<n) for j,(m,s) in enumerate(zip(M,rel[1]))]
    def contains(v):
        z=allm
        for i in bits(v): z&=see[i]
        return z
    must={}; cond=set()
    for k in (2,3,4,5):
        for S in C(range(n),k):
            v=low; z=allm
            for i in S: v&=~cl[i]; z&=~see[i]
            cs=comps(g,S)
            if k>=3 and (k==3 or len(cs)>1) and not v:
                must[z]=("hole",S)
            if k<=4:
                ap=contains(v)
                if k!=2:
                    h=0
                    for c in cs: h|=contains(c)
                    ap&=h
                if ap: cond.add((ap,z))
    Cs=list(R(range(n),3)); pos={c:i for i,c in enumerate(Cs)}
    moves=[{pos[tuple(sorted(d))] for d in product(*(bits(cl[i]) for i in c))} for c in Cs]
    pool=allm
    while True:
        old=pool
        for z in must:
            v=z&pool
            if not v: return "obligation",None
            for j in bits(pool&~v):
                if not comp[j]&v: pool &= ~(1<<j)
        for ap,z in cond:
            v=z&pool
            for j in bits(pool&ap):
                if not rel[0][j]&v: pool &= ~(1<<j)
        if old!=pool: continue
        full=low|(pool<<n)
        T=[full&~(adj[i]|adj[j]|adj[k]) for i,j,k in Cs]
        while all(T):
            if any(not T[pos[c]]>>r&1 for c,r in marked): return "marked",None
            H={}
            for t in set(T):
                z=0
                for j in bits(t):
                    z|=adj[j]
                    if z&full==full: break
                H[t]=z
            U=[]
            for v,ds in zip(T,moves):
                for d in ds:
                    v &= H[T[d]]
                    if not v: break
                U.append(v)
            if T==U: break
            T=U
        if not all(T): return "opening",None
        obs={s>>n:("opening",c) for c,s in zip(Cs,T) if not s&low}
        for c,r in marked:
            for d in moves[pos[c]]:
                s=T[d]&adj[r]
                if not s: return "marked",None
                if not s&low: obs[s>>n]=("reply",Cs[d],c,r)
        new=obs.keys()-must.keys()
        if not new:
            return "live",(M,pool,T,pos,adj,must)
        for z in new: must[z]=obs[z]
def options(t,n,M):
    return [(0,i) if i<n else (1,M[i-n]) for i in bits(t)]
def take(g,opt):
    return (add(g,opt[1]),len(g)) if opt[0] else (g,opt[1])
def image(m,p): return bm(p[i] for i in bits(m))
def autom(g,marked,desc=None):
    # Pointwise stabilize the names in the construction and preserve all
    # bit-order tie breaks on private witnesses by using ONLY identity here.
    return [tuple(range(len(g)))]
A=(0,1,2); B=(3,4,5)
start=monotonic()
for a,b,w in [(3,3,4),(3,7,4),(7,7,35),(7,7,615),(7,7,5871),(7,7,32767)]:
    g=seed(a,b,w); st,data=analyze(g,w,(),())
    if not data:
        print("closed at seed",(a,b,w),st,flush=True);continue
    M,pool,T,pos,adj,must=data
    # Any triple in a clique can be named as the opening shore; in other
    # shapes use one of the two actual shores.
    qs=list(C(range(6),3)) if a==b==7 else [A,B]
    c0=min(qs,key=lambda c:T[pos[c]].bit_count())
    c1=tuple(i for i in range(6) if i not in c0)
    rr=options(T[pos[c0]],12,M); rh=Counter(); xh=Counter(); live=[]
    P0=[M[j] for j in bits(pool)]
    print("seed",(a,b,w),"opening",c0,"roots",len(rr),flush=True)
    if w==32767:
        # Full private clique is invariant under the entire group, as is
        # the seed game before any r-dependent ranking has been chosen.
        pp=[p+tuple(i+6 for i in p) for p in permutations(range(6))
            if {p[i] for i in c0}==set(c0)]
        def orbit(t):
            flag,m=t
            return min((flag,image(m,p) if flag else p[m]) for p in pp)
        rr=sorted({orbit(t) for t in rr})
        print("full clique root orbits",len(rr),flush=True)
    for root in rr:
        if monotonic()-start>234: break
        h,r=take(g,root)
        st,D=analyze(h,w,((c0,r),),(r,),P0 if root[0] else None)
        rh[st]+=1
        if not D: continue
        M1,p1,T1,pos1,adj1,must1=D
        xs=options(T1[pos1[c1]]&adj1[r],len(h),M1)
        P1=[M1[j] for j in bits(p1)]
        for opt in xs:
            if monotonic()-start>234: break
            f,x=take(h,opt)
            # Optimizing x is allowed here because both cops' configurations
            # refer only to Q. The lexicographic r score uniquely fixes the
            # identity-as-witness flag and the mask to the six witnesses.
            st,D2=analyze(f,w,((c0,r),(c1,x)),(r,x),P1 if opt[0] else None)
            xh[st]+=1
            if D2:
                M2,p2,T2,pos2,adj2,must2=D2
                k,desc,z=min(((z&p2).bit_count(),desc,z&p2) for z,desc in must2.items())
                live.append((root,opt,k,desc,[M2[j] for j in bits(z)][:12]))
    print("joint refinement",(a,b,w),"roots classified",dict(rh),"of",len(rr),
          "switches classified",dict(xh),"first residual obligations",live[:8],
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>234: break
```
