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
def bm(it): return sum(1<<j for j in it)
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
def pat(g,S): return bm(i for i,(u,v) in enumerate(C(S,2)) if g[u]>>v&1)
P=[list(C(range(n),2)) for n in range(7)]
def slots(es): return tuple(P[6].index(e) for e in es)
one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
paths=set()
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e=bm(slots(tuple(sorted(t)) for t in zip(p,p[1:])))
    paths.add(e)
    one[proj(e,slots(P[5]))].add(proj(e,slots((i,5) for i in range(5))))
    t=proj(e,slots(P[4]))
    m,n=(proj(e,slots((i,j) for i in range(4))) for j in (4,5))
    two[e>>14&1][t][m].add(n)

def seed(a,b,w):
    g=[0]*12
    for i,j in (list(product(range(3),range(3,6)))+[(i,i+6) for i in range(6)]+
                [(h+i,h+j) for h,k in ((0,a),(3,b)) for t,(i,j) in enumerate(P[3]) if k>>t&1]+
                [(6+i,6+j) for t,(i,j) in enumerate(P[6]) if w>>t&1]):
        g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)
def add(g,m):
    return tuple(s|((m>>i&1)<<len(g)) for i,s in enumerate(g))+(m,)
@lru_cache(None)
def coord(n,j):
    k=1<<j
    return (((1<<(1<<n))-1)//((1<<k)+1))<<k
@lru_cache(maxsize=18000)
def cube(n,S,h):
    z=(1<<(1<<n))-1
    for i,s in enumerate(S): z &= coord(n,s) if h>>i&1 else ~coord(n,s)
    return z
def improve(w,subs,link=0):
    def val(i,j,t):
        if i in subs and j in subs: return link
        if i in subs: return subs[i]>>(6+j)&1
        if j in subs: return subs[j]>>(6+i)&1
        return w>>t&1
    v=bm(t for t,(i,j) in enumerate(P[6]) if val(i,j,t))
    return (v.bit_count(),-v)>(w.bit_count(),-w)
def priv(m):
    q=m&63
    return q.bit_length()-1 if q.bit_count()==1 else -1
def comps(g,S):
    s=bm(S); out=[]
    while s:
        v=s&-s
        while True:
            z=v
            for i in bits(v): z |= s&~g[i]
            if z==v: break
            v=z
        out.append(v); s^=v
    return out

# A token (0,i) denotes a named vertex, (1,m) a new vertex with mask m.
def solve(g,w,marked,opening):
    n=len(g); low=(1<<n)-1
    ok=((1<<(1<<n))-1)&~cube(n,tuple(range(6)),0)
    for S in C(range(n),5):
        for h in one.get(pat(g,S),()): ok &= ~cube(n,S,h)
    M=[]
    for m in bits(ok):
        i=priv(m)
        if i>=0:
            if improve(w,{i:m}): continue
            if any(j>=0 and j!=i and improve(w,{i:m,j:g[t]},m>>t&1)
                   for t in range(12,n) for j in [priv(g[t])]): continue
        M.append(m)
    l=len(M); allm=(1<<l)-1
    cl=[s|1<<i for i,s in enumerate(g)]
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
                for d in hs: bad|=groups[d]
                if bad:
                    keep=~bad
                    for j in bits(groups[h]): rel[e][j]&=keep
    private=[(j,priv(m),m) for j,m in enumerate(M) if priv(m)>=0]
    for h,(j,i,m) in enumerate(private):
        for k,f,t in private[:h]:
            if i==f: continue
            for e in (0,1):
                if improve(w,{i:m,f:t},e):
                    rel[e][j]&=~(1<<k); rel[e][k]&=~(1<<j)
    comp=[s|t|1<<j for j,(s,t) in enumerate(zip(*rel))]
    adj=[v|(see[i]<<n) for i,v in enumerate(cl)]+[
         m|((v|1<<j)<<n) for j,(m,v) in enumerate(zip(M,rel[1]))]
    def contains(s):
        v=allm
        for i in bits(s): v &= see[i]
        return v
    must=set(); cond=set()
    for k in range(2,6):
        for S in C(range(n),k):
            v=low; z=allm
            for i in S: v&=~cl[i]; z&=~see[i]
            cs=comps(g,S)
            if k>=3 and (k==3 or len(cs)>1) and not v: must.add(z)
            if k<=4:
                applies=contains(v)
                if k!=2:
                    u=0
                    for c in cs: u|=contains(c)
                    applies&=u
                if applies: cond.add((applies,z))
    Cs=list(R(range(n),3)); pos={c:i for i,c in enumerate(Cs)}
    moves=[{pos[tuple(sorted(d))] for d in product(*(bits(cl[i]) for i in c))} for c in Cs]
    pool=allm
    while True:
        old=pool
        for z in must:
            v=z&pool
            if not v: return "small",[]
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
            if any(not (T[pos[c]]>>r&1) for c,r in marked): return "root",[]
            H={}
            for t in set(T):
                z=0
                for j in bits(t):
                    z|=adj[j]
                    if z&full==full: break
                H[t]=z
            U=[]
            for t,ds in zip(T,moves):
                v=t
                for d in ds:
                    v &= H[T[d]]
                    if not v: break
                U.append(v)
            if T==U: break
            T=U
        if not all(T): return "opening",[]
        for v in set(t>>n for t in T if not t&low):
            if v not in must: must.add(v)
            for j in bits(pool&~v):
                if not comp[j]&v: pool &= ~(1<<j)
        if old==pool: break
    t=T[pos[opening]]
    if marked: t &= adj[marked[0][1]]
    return "live",[(0,j) if j<n else (1,M[j-n]) for j in bits(t)]

A=(0,1,2); B=(3,4,5)
# These are all the distinct Turn 5 shore openings with <=5 candidate roots.
# Recompute the roots rather than interpreting an ambiguous vertex/mask integer.
cases=[(0,3,16384,B),(0,7,4096,B),(1,3,16384,B),(1,7,4096,B),
       (3,3,4,A),(3,3,32,A),(3,7,4,B),(3,7,32,A),(3,7,4096,B),
       (7,7,1,A),(7,7,35,A),(7,7,69,A),(7,7,4301,A)]
start=monotonic(); surviving=[]; switches=Counter()
for a,b,w,C0 in cases:
    g=seed(a,b,w); C1=A if C0==B else B
    status,roots=solve(g,w,[],C0)
    assert status=="live" and 1<=len(roots)<=5
    row=[]
    for new,m in roots:
        h=add(g,m) if new else g; r=len(g) if new else m
        assert all(pat(h,S) not in paths for S in C(range(len(h)),6))
        status,xs=solve(h,w,[(C0,r)],C1)
        if status=="live":
            surviving.append((a,b,w,C0,(new,m),xs))
        row.append(((new,m),status,len(xs)))
    print("root refinement",(a,b,w,C0),row,flush=True)
print("remaining rooted branches",len(surviving),"switch witnesses",sum(len(s[-1]) for s in surviving),
      "elapsed",round(monotonic()-start,1),flush=True)
for a,b,w,C0,root,xs in sorted(surviving,key=lambda s:len(s[-1])):
    if monotonic()-start>235:
        print("not tested at switch depth",(a,b,w,C0,root),len(xs)); continue
    C1=A if C0==B else B
    g=seed(a,b,w); new,m=root
    h=add(g,m) if new else g; r=len(g) if new else m
    first=None; hist=Counter()
    for nx,mx in xs:
        if monotonic()-start>245: break
        f=add(h,mx) if nx else h; x=len(h) if nx else mx
        assert f[r]>>x&1 and all(not (f[x]>>i&1) for i in C1)
        assert all(pat(f,S) not in paths for S in C(range(len(f)),6))
        status,_=solve(f,w,[(C0,r),(C1,x)],C1)
        switches[status]+=1; hist[status]+=1
        if status=="live":
            first=(nx,mx)
            break
    print("switch refinement",(a,b,w,C0,root),len(xs),dict(hist),
          "first unresolved",first,"closed",sum(hist.values())==len(xs) and first is None,flush=True)
print("total tested switch branches",dict(switches),"seconds",round(monotonic()-start,1))
```
