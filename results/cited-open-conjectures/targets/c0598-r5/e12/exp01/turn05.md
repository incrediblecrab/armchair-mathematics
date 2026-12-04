```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations as pm, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def mask(it): return sum(1<<i for i in it)
def proj(m,S): return mask(i for i,s in enumerate(S) if m>>s&1)
def pat(g,S): return mask(i for i,(u,v) in enumerate(cb(S,2)) if g[u]>>v&1)
E=[list(cb(range(n),2)) for n in range(7)]
def slots(es): return tuple(E[6].index(e) for e in es)
one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in pm(range(6)):
    if p[0]>p[-1]: continue
    h=mask(slots(tuple(sorted(e)) for e in zip(p,p[1:])))
    one[proj(h,slots(E[5]))].add(proj(h,slots((i,5) for i in range(5))))
    t=proj(h,slots(E[4]))
    m,n=(proj(h,slots((i,j) for i in range(4))) for j in (4,5))
    two[h>>14&1][t][m].add(n)

def build(a,b,w):
    g=[0]*12
    for i,j in (list(product(range(3),range(3,6)))+[(i,i+6) for i in range(6)]+
                [(h+i,h+j) for h,k in ((0,a),(3,b)) for t,(i,j) in enumerate(E[3]) if k>>t&1]+
                [(6+i,6+j) for t,(i,j) in enumerate(E[6]) if w>>t&1]):
        g[i]|=1<<j; g[j]|=1<<i
    return g
@lru_cache(None)
def coord(n,j):
    k=1<<j
    return (((1<<(1<<n))-1)//((1<<k)+1))<<k
@lru_cache(maxsize=8000)
def cube(n,S,h):
    m=(1<<(1<<n))-1
    for j,s in enumerate(S): m &= coord(n,s) if h>>j&1 else ~coord(n,s)
    return m
def best(w,v): return (v.bit_count(),-v)>(w.bit_count(),-w)
def replace(w,subs,link):
    def val(i,j,t):
        if i in subs and j in subs: return link
        if i in subs: return subs[i]>>(6+j)&1
        if j in subs: return subs[j]>>(6+i)&1
        return w>>t&1
    return mask(t for t,(i,j) in enumerate(E[6]) if val(i,j,t))
def masks(g,w):
    n=len(g); ok=((1<<(1<<n))-1)&~cube(n,tuple(range(6)),0)
    for S in cb(range(n),5):
        for h in one.get(pat(g,S),()): ok &= ~cube(n,S,h)
    M=[]
    for m in bits(ok):
        q=m&63
        if q.bit_count()==1 and best(w,replace(w,{q.bit_length()-1:m},0)): continue
        M.append(m)
    return M

def comps(g,S):
    s=mask(S); cs=[]
    while s:
        m=s&-s
        while True:
            v=m
            for i in bits(m): v|=s&~g[i]
            if v==m: break
            m=v
        cs.append(m); s^=m
    return cs
def engine(a,b,w):
    g=build(a,b,w); M=masks(g,w); l=len(M); allm=(1<<l)-1
    see=[mask(j for j,m in enumerate(M) if m>>i&1) for i in range(12)]
    ok=[[allm]*l for _ in range(2)]
    for S in cb(range(12),4):
        t=pat(g,S)
        if all(t not in d for d in two): continue
        groups=[allm]
        for s in S: groups=[x&~see[s] for x in groups]+[x&see[s] for x in groups]
        for e in (0,1):
            for h,hs in two[e].get(t,{}).items():
                if not groups[h]: continue
                bad=0
                for k in hs: bad|=groups[k]
                if bad:
                    keep=~bad
                    for j in bits(groups[h]): ok[e][j]&=keep
    priv=[(j,(m&63).bit_length()-1,m) for j,m in enumerate(M) if (m&63).bit_count()==1]
    for u,(j,i,m) in enumerate(priv):
        for k,f,t in priv[:u]:
            if i==f: continue
            v=replace(w,{i:m,f:t},0)
            edge=1<<E[6].index(tuple(sorted((i,f))))
            for e in (0,1):
                if best(w,v|(e*edge)):
                    ok[e][j]&=~(1<<k); ok[e][k]&=~(1<<j)
    compat=[x|y|1<<j for j,(x,y) in enumerate(zip(*ok))]
    cl=[s|1<<i for i,s in enumerate(g)]
    def seesall(s):
        v=allm
        for i in bits(s): v &= see[i]
        return v
    unconditional=[]; conditional=[]
    for k in range(2,6):
        for S in cb(range(12),k):
            named=4095; new=allm
            for i in S:
                named &= ~cl[i]; new &= ~see[i]
            cs=comps(g,S)
            if k>=3 and (k==3 or len(cs)>1) and not named:
                unconditional.append(new)
            if k<=4:
                applies=seesall(named)
                if k!=2:
                    v=0
                    for c in cs: v |= seesall(c)
                    applies &= v
                if applies: conditional.append((applies,new))
    allC=list(cr(range(12),3))
    pos={C:i for i,C in enumerate(allC)}
    moves=[sorted({pos[tuple(sorted(d))] for d in product(*(bits(cl[i]) for i in C))}) for C in allC]
    adj=[s|(see[i]<<12) for i,s in enumerate(cl)]+[m|((ok[1][j]|1<<j)<<12) for j,m in enumerate(M)]
    pool=allm
    def prop():
        nonlocal pool
        while True:
            old=pool
            for z in unconditional:
                v=z&pool
                if not v: return False
                for j in bits(pool&~v):
                    if not compat[j]&v: pool^=1<<j
            for applies,z in conditional:
                need=applies&pool; v=z&pool
                if v:
                    for j in bits(need):
                        if not ok[0][j]&v: pool^=1<<j
                else: pool&=~need
            if pool==old: return True
    # Interleave extension consistency with the named-cop game. A mandatory
    # opening with no named winning robber needs an actually coexisting type.
    while True:
        if not prop(): return l,0,0,0,"holes",[]
        full=4095|(pool<<12)
        T=[full&~(adj[i]|adj[j]|adj[k]) for i,j,k in allC]
        while all(T):
            H={}
            for t in set(T):
                z=0
                for j in bits(t):
                    z |= adj[j]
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
        if not all(T): return l,pool.bit_count(),0,0,"game",[]
        old=pool
        for v in set(t>>12 for t in T if not t&4095):
            for j in bits(pool&~v):
                if not compat[j]&v: pool^=1<<j
        if pool==old: break
    D=[T[pos[c]] for c in ((0,1,2),(3,4,5))]
    return l,pool.bit_count(),D[0].bit_count(),D[1].bit_count(),"live",[
        [(j if j<12 else M[j-12]) for j in bits(t)] for t in D]

cases={(0,0):[0],(0,1):[0],(0,3):[0,16384,28672],(0,7):[0,4096,28672],
       (1,1):[0],(1,3):[0,16384,28672],(1,7):[0,4096,28672],
       (3,3):[0,4,32,35,608,615],
       (3,7):[0,4,32,35,608,615,4096,4108,5856,5871,28672,28700,32735,32736,32767],
       (7,7):[0,1,4,31,35,69,615,4301,5871,5887,14063,16383,30719,32767]}
start=monotonic(); H=Counter(); alive=[]
for (a,b),ws in cases.items():
    row=[]
    for w in ws:
        pre,post,ra,rb,status,roots=engine(a,b,w)
        row.append((w,pre,post,ra,rb,status))
        if status=="live":
            alive.append((a,b,w,ra,rb))
            if min(ra,rb)<=5:
                print("small opening",(a,b,w),("A","B")[rb<ra],roots[rb<ra],flush=True)
        H[status]+=1
    print((a,b),row,flush=True)
print("totals",dict(H),"surviving shore-root count (better shore per seed)",sum(min(i,j) for a,b,w,i,j in alive),"sec",round(monotonic()-start,2))
```
