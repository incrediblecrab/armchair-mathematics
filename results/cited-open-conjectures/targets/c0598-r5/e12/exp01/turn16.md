```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

# Last t=5 branch. First derive the forced pair witnesses by propagation,
# not by assuming that the displayed singleton is the only obligation.
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def bm(it): return sum(1<<i for i in it)
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
def pat(g,S): return bm(i for i,(u,v) in enumerate(C(S,2)) if g[u]>>v&1)
def add(g,m): return tuple(v|(((m>>i)&1)<<len(g)) for i,v in enumerate(g))+(m,)
def p6(g):
    def go(p,av):
        if len(p)==6: return p
        u=p[-1]; rest=av&~(g[u]|1<<u)
        for v in bits(av&g[u]):
            h=go(p+(v,),rest)
            if h: return h
    return next((h for i in range(len(g)) if (h:=go((i,),((1<<len(g))-1)^(1<<i)))),None)
Q=tuple(range(6)); E=tuple(C(Q,2))
seed=tuple((63^(1<<i))|1<<(6+i) for i in Q)+tuple(((63^(1<<i))<<6)|1<<i for i in Q)
def slots(es): return tuple(E.index(t) for t in es)
one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(Q):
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

def analyze(g,parent=None,marks=(),required=()):
    n=len(g); low=(1<<n)-1
    if parent is None:
        kset=((1<<(1<<n))-1)&~cube(n,Q,0)
    else:
        z=bm(parent); kset=z|(z<<(1<<(n-1)))
    for S in C(range(n),5):
        if parent is not None and n-1 not in S: continue
        for h in one.get(pat(g,S),()): kset&=~cube(n,S,h)
    M=[]
    for m in bits(kset):
        q=m&63
        if q.bit_count()==1 and any(
            (g[i]&63).bit_count()==1 and (g[i]&63)!=q and not m>>i&1 for i in range(6,n)):
            continue
        M.append(m)
    l=len(M); F=(1<<l)-1
    seen=[bm(j for j,m in enumerate(M) if m>>i&1) for i in range(n)]
    cl=[v|1<<i for i,v in enumerate(g)]
    rel=[[F]*l for _ in range(2)]
    for S in C(range(n),4):
        k=pat(g,S)
        if all(k not in d for d in two): continue
        groups=[F]
        for s in S: groups=[v&~seen[s] for v in groups]+[v&seen[s] for v in groups]
        for e in (0,1):
            for h,hs in two[e].get(k,{}).items():
                if not groups[h]: continue
                z=0
                for k1 in hs: z|=groups[k1]
                if z:
                    for j in bits(groups[h]): rel[e][j]&=~z
    private=[bm(j for j,m in enumerate(M) if m&63==1<<i) for i in Q]
    allp=sum(private)
    for c in private:
        keep=~(allp^c)
        for j in bits(c): rel[0][j]&=keep
    comp=[x|y|1<<j for j,(x,y) in enumerate(zip(*rel))]
    adj=[s|(seen[i]<<n) for i,s in enumerate(cl)]+[
         m|((y|1<<i)<<n) for i,(m,y) in enumerate(zip(M,rel[1]))]
    def contains(v):
        z=F
        for i in bits(v): z&=seen[i]
        return z
    def union(rows,src,target):
        acc=0
        for i in bits(src):
            acc|=rows[i]
            if acc&target==target: break
        return acc
    must={}; cond=set()
    for m in required:
        if not any(s&4095==m for s in g[12:]):
            must[bm(j for j,v in enumerate(M) if v&4095==m)]=("pair",m)
    for k in range(2,7):
        for S in C(range(n),k):
            v=low; z=F
            for i in S: v&=~cl[i]; z&=~seen[i]
            cs=comps(g,S)
            if 3<=k<=5 and not v and (k==3 or len(cs)>1): must[z]=("small",S)
            if k==6 and not v and len(cs)<6 and any(
                sum(c.bit_count() for c in L)==3 for k1 in range(1,4) for L in C(cs,k1)):
                must[z]=("nonclique33",S)
            if k<=4:
                ap=contains(v)
                if k!=2:
                    h=0
                    for c in cs: h|=contains(c)
                    ap&=h
                if ap: cond.add((ap,z))
            if k==5:
                ap=0; s=bm(S)
                for L in C(S,3):
                    m=bm(L); rest=s^m
                    if all(cl[i]&rest==rest for i in L): ap|=contains(m)
                if len(cs)==5: ap &= ~contains(s)
                ap&=contains(v)
                if ap: cond.add((ap,z))
    Cs=list(CR(range(n),3)); pos={c:i for i,c in enumerate(Cs)}
    moves=[{pos[tuple(sorted(d))] for d in product(*(bits(cl[i]) for i in c))} for c in Cs]
    pool=F
    while True:
        old=pool
        for z,desc in must.items():
            targets=pool&~z; src=pool&z
            if not src: return ("obligation",desc),None
            if targets: pool &= ~targets|union(comp,src,targets)
        for ap,z in cond:
            targets=ap&pool
            if targets: pool &= ~targets|union(rel[0],z&pool,targets)
        if pool!=old: continue
        full=low|(pool<<n); T=[full&~(adj[i]|adj[j]|adj[k]) for i,j,k in Cs]
        while all(T):
            for c,r in marks:
                if not T[pos[c]]>>r&1: return ("marked",c,r),None
            H={t:union(adj,t,full) for t in set(T)}
            U=[]
            for v,ds in zip(T,moves):
                for d in ds:
                    v &= H[T[d]]
                    if not v: break
                U.append(v)
            if U==T: break
            T=U
        if not all(T): return ("opening",Cs[T.index(0)]),None
        oldn=len(must)
        for c,v in zip(Cs,T):
            if not v&low: must.setdefault(v>>n,("opening",c))
        for c,r in marks:
            for d in moves[pos[c]]:
                v=T[d]&adj[r]
                if not v: return ("reply",c,r,Cs[d]),None
                if not v&low: must.setdefault(v>>n,("reply",Cs[d],c,r))
        if len(must)==oldn: break
    return ("live",),(M,pool,must,T,pos)

start=monotonic()
st,D=analyze(seed)
assert D
M,pool,must,T,pos=D
forced={M[(z&pool).bit_length()-1] for z in must if (z&pool).bit_count()==1}
pairMasks={bm(s) for s in E}
print("seed pool",pool.bit_count(),"forced singleton masks",sorted(forced),flush=True)
assert pairMasks<=forced
H=seed
for m in sorted(pairMasks): H=add(H,m)
assert p6(H) is None
for m,v in C(sorted(pairMasks),2):
    assert p6(add(add(seed,m),v|(1<<12))) is not None
print("Joint core: 15 mandatory pair witnesses, 105 mutual edges forbidden individually;",
      "full 27-vertex core induced P6",p6(H),flush=True)

# Before enumerating rooted states, insert mandatory witnesses (not chosen
# by a cop); none of these steps requires picking any of their mutual links.
# Prefer witnesses whose pair-intersections break symmetry quickly.
P0=[M[j] for j in bits(pool)]
order=[3,12,48,5,18]
g=seed; parent=P0; Dlast=None
for m in order:
    g=add(g,m)
    st,Dlast=analyze(g,parent,required=pairMasks)
    if not Dlast:
        print("CLOSED t=5 after forced additions",order[:len(g)-12],st,flush=True)
        break
    M,pool,must,T,pos=Dlast
    roots=min((T[pos[c]].bit_count(),c) for c in C(Q,3))
    small=sorted(((z&pool).bit_count(),str(desc)) for z,desc in must.items())[:3]
    print("forced additions",order[:len(g)-12],"pool",pool.bit_count(),
          "best shore",roots,"tightest obligations",small,"seconds",round(monotonic()-start,1),flush=True)
    parent=[M[j] for j in bits(pool)]
    if monotonic()-start>65 or len(g)>=16: break

if Dlast:
    M,pool,must,T,pos=Dlast
    _,c=min((T[pos[c]].bit_count(),c) for c in C(Q,3))
    opp=tuple(i for i in Q if i not in c)
    roots=[(0,j) if j<len(g) else (1,M[j-len(g)]) for j in bits(T[pos[c]])]
    counts=Counter(); residual=[]
    for flag,m in roots:
        if monotonic()-start>245: break
        h=add(g,m) if flag else g; r=len(g) if flag else m
        st,data=analyze(h,parent if flag else None,((c,r),),pairMasks)
        counts[st[0]]+=1
        if data:
            Ms,z,ms,tt,pp=data; n=len(h)
            candidates=[(0,j) if j<n else (1,Ms[j-n]) for j in bits(tt[pp[opp]])
                        if (h[r]>>j&1 if j<n else Ms[j-n]>>r&1)]
            residual.append(((flag,m),candidates))
    print("shore refinement",c,"of",len(roots),"classified",dict(counts),
          "unexamined",len(roots)-sum(counts.values()),"surviving switches",residual,flush=True)
print("elapsed seconds",round(monotonic()-start,1))
```
