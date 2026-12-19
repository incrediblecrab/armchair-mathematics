```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations as pm, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

# Close or refine the last zero-private-edge branch: Q is a clique,
# r sees exactly B, x sees A and r. Every private vertex misses r,x,
# by the witness normalization: none of the selected six sees either.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def bm(it): return sum(1<<i for i in it)
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
def pat(g,S): return bm(i for i,(u,v) in enumerate(cb(S,2)) if g[u]>>v&1)
def add(g,m): return tuple(v|((m>>i&1)<<len(g)) for i,v in enumerate(g))+(m,)
def private(m): return bool(m&63) and (m&63).bit_count()==1
E=list(cb(range(6),2))
def slots(es): return tuple(E.index(t) for t in es)
one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
paths=set()
for p in pm(range(6)):
    if p[0]>p[-1]: continue
    e=bm(slots(tuple(sorted(t)) for t in zip(p,p[1:])))
    paths.add(e)
    one[proj(e,slots(cb(range(5),2)))].add(proj(e,slots((i,5) for i in range(5))))
    h=proj(e,slots(cb(range(4),2)))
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
def components(g,S):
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

g=tuple(63^(1<<i) for i in range(6))
for i in range(6): g=add(g,1<<i)
g=add(add(g,56),4103)
assert len(g)==14 and all(pat(g,S) not in paths for S in cb(range(14),6))
A=(0,1,2); B=(3,4,5)
marked0=((A,12),(B,13))
aut0=[p+tuple(i+3 for i in q)+tuple(i+6 for i in p)+tuple(i+9 for i in q)+(12,13)
      for p,q in product(pm(range(3)),repeat=2)]
def image(m,f): return bm(f[i] for i in bits(m))
def analyze(g,marked,parent):
    n=len(g); low=(1<<n)-1
    if parent is None:
        kset=((1<<(1<<n))-1)&~cube(n,tuple(range(6)),0)
    else:
        # Parent types are upper bounds for unnamed vertices on either side
        # of the newest adjacency bit. They are not actual vertices.
        z=bm(parent)
        kset=z|(z<<(1<<(n-1)))
    for S in cb(range(n),5):
        if parent is not None and n-1 not in S: continue
        for h in one.get(pat(g,S),()): kset&=~cube(n,S,h)
    M=[]
    for m in bits(kset):
        if private(m) and (m&12288 or (m>>6)&63&~(m&63)): continue
        if private(m) and any(private(g[i]) and g[i]&63 != m&63 and m>>i&1 for i in range(14,n)): continue
        M.append(m)
    l=len(M); allm=(1<<l)-1
    see=[bm(j for j,m in enumerate(M) if m>>i&1) for i in range(n)]
    cl=[v|1<<i for i,v in enumerate(g)]
    rel=[[allm]*l for _ in range(2)]
    for S in cb(range(n),4):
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
    cols=[bm(j for j,m in enumerate(M) if m&63==1<<i) for i in range(6)]
    priv=sum(cols)
    for c in cols:
        keep=~(priv^c)
        for j in bits(c): rel[1][j]&=keep
    comp=[x|y|1<<j for j,(x,y) in enumerate(zip(*rel))]
    adj=[s|(see[i]<<n) for i,s in enumerate(cl)]+[
        m|((s|1<<j)<<n) for j,(m,s) in enumerate(zip(M,rel[1]))]
    def contains(v):
        z=allm
        for i in bits(v): z&=see[i]
        return z
    must={}; cond=set()
    for k in (2,3,4,5):
        for S in cb(range(n),k):
            v=low; z=allm
            for i in S: v&=~cl[i]; z&=~see[i]
            cs=components(g,S)
            if k>=3 and (k==3 or len(cs)>1) and not v:
                must[z]=("hole",S)
            if k<=4:
                ap=contains(v)
                if k!=2:
                    h=0
                    for c in cs: h|=contains(c)
                    ap&=h
                if ap: cond.add((ap,z))
    Cs=list(cr(range(n),3)); pos={c:i for i,c in enumerate(Cs)}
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
            # Only current obligations need be used for the next splitting
            # decision; older larger sets are still sound domination cuts.
            opts=[((z&pool).bit_count(),desc,z&pool) for z,desc in must.items()]
            return "live",(M,pool,min(opts,key=lambda x:(x[0],x[1][0]=="hole",x[1])))
        for z in new: must[z]=obs[z]

def stabilizer(aut,desc):
    # Must fix the selected obligation, not just the current named graph.
    if desc[0]=="hole" or desc[0]=="opening":
        return [f for f in aut if {f[i] for i in desc[1]}==set(desc[1])]
    return [f for f in aut if f[desc[3]]==desc[3] and
            all({f[i] for i in c}==set(c) for c in desc[1:3])]
deadline=monotonic()+235
hist=Counter(); frontier=[]; first={}; explored=0
def branch(g,marked,aut,parent,steps):
    global explored
    if monotonic()>deadline or len(g)>16:
        frontier.append(steps); return
    explored+=1
    status,data=analyze(g,marked,parent)
    hist[len(steps),status]+=1
    if not data: return
    M,pool,(k,desc,z)=data
    assert k
    fs=stabilizer(aut,desc)
    opts={M[j] for j in bits(z)}
    rr=sorted(m for m in opts if m==min(image(m,f) for f in fs))
    assert {image(m,f) for m in rr for f in fs}==opts
    if len(steps) not in first:
        first[len(steps)]=(steps,len(g),pool.bit_count(),desc,k,len(rr),rr[:12])
        print("first split at depth",len(steps),first[len(steps)],flush=True)
    P=[M[j] for j in bits(pool)]
    for m in rr:
        n=len(g); nxt=add(g,m)
        marks=marked if desc[0]=="hole" else marked+((desc[1],n),)
        ax=[f+(n,) for f in fs if image(m,f)==m]
        branch(nxt,marks,ax,P,steps+((desc,m),))

branch(g,marked0,aut0,None,())
print("nodes",explored,"by depth/status",dict(sorted(hist.items())),
      "unresolved frontier by depth",dict(Counter(map(len,frontier))))
print("first unresolved full branch from masks (56,4103)",frontier[:1],
      "exhaustively closed",not frontier)
```
