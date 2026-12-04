```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
import hashlib, struct

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def edge(g,i,j):
    g[i] |= 1<<j
    g[j] |= 1<<i

def paths(g,k=6):
    out=[0]*k
    def dfs(u,blocked,d):
        out[d-1]+=1
        if d<k:
            for t in bits(g[u]&~blocked):
                dfs(t,blocked|g[u]|1<<u,d+1)
    for i in range(len(g)):
        dfs(i,1<<i,1)
    assert all(v%2==0 for v in out[1:])
    return [out[0]]+[v//2 for v in out[1:]]

def host(r,tr,edges):
    g=list(r)+[0]*(len(tr)+1)
    for i,t in enumerate(tr,13):
        for j in bits(t|1<<12):
            edge(g,i,j)
    for i,j in edges:
        edge(g,i+13,j+13)
    return tuple(g)

def components(g,mask):
    while mask:
        c=mask&-mask
        while True:
            bigger=c
            for i in bits(c):
                bigger |= g[i]&mask
            if bigger==c:break
            c=bigger
        yield c
        mask ^= c

# Independent retrograde: unordered placements with repetitions, explicitly
# enumerate every simultaneous move instead of contracting ordered cop axes.
def solve(g,k,zone):
    n=len(g)
    N=[t|1<<i for i,t in enumerate(g)]
    C=list(combinations_with_replacement(range(n),k))
    ix={p:i for i,p in enumerate(C)}
    M=[list(bits(t)) for t in N]
    moves=[tuple({ix[tuple(sorted(q))] for q in product(*(M[i] for i in p))})
           for p in C]
    def safe(p):
        s=zone
        for i in p:s &= ~N[i]
        return s
    T=[safe(p) for p in C]
    @lru_cache(None)
    def dilate(t):
        a=0
        for i in bits(t):a |= N[i]
        return a&zone
    hist=[]
    while True:
        hist.append(sum(t.bit_count() for t in T))
        D=list(map(dilate,T))
        U=[]
        for i,p in enumerate(C):
            a=T[i]
            for j in moves[i]:
                a &= D[j]
                if not a:break
            U.append(a)
        if U==T:break
        T=U
    return C,T,hist

r0=(1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118)
r1=(682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)
tr0=(0,0,0,234,234,597,597,3968,3968)
# The unique minimal pairwise P6-free completion of this trace list
# includes exactly the edges that are necessary already on two traces.
f0=[(i,j) for i,j in combinations(range(len(tr0)),2)
    if paths(host(r0,[tr0[i],tr0[j]],[]))[-1]]
G22=host(r0,tr0,f0)
G23=host(r1,(85,)*5+(0,)*5,product(range(5),range(5,10)))
for g in (G22,G23):
    n=len(g)
    N=[t|1<<i for i,t in enumerate(g)]
    allv=(1<<n)-1
    zone=(1<<12)-1
    delta=max(a.bit_count() for a in g)
    assert g[12].bit_count()==delta
    assert list(components(g,allv^N[12]))==[zone]
    assert list(components(g,allv))==[allv]
    counts=paths(g)
    assert counts[-1]==0
    C,T,hist=solve(g,2,zone)
    assert all(T)
    U,free,h3=solve(g,3,allv)
    dom=[p for p in U if N[p[0]]|N[p[1]]|N[p[2]]==allv]
    assert dom and not any(free)

    # Seek a simpler certificate than the entire fixed point: if N_R[r]
    # cannot be dominated by two cops neither of whom stands on r, the
    # robber can always choose a safe reply. Verify this even for cop pairs
    # not reachable in one move from any safe state.
    failures=[]
    checked=0
    min_replies=12
    for r in range(12):
        for a,b in C:
            if r in (a,b):continue
            replies=N[r]&zone&~(N[a]|N[b])
            checked+=1
            min_replies=min(min_replies,replies.bit_count())
            if not replies:failures.append((r,a,b))
    # For the 23-host, five X have identical moves on R, as do
    # v and five Y. Compress the local checks by these cop types.
    reps=list(range(12))+[12,13] if n==23 else list(range(n))
    if n==23:
        assert all(N[a]&zone==0 for a in [12,*range(18,23)])
        assert all(N[a]&zone==85 for a in range(13,18))
    missing=Counter()
    for r in range(12):
        for a,b in combinations_with_replacement([x for x in reps if x!=r],2):
            missing[(N[r]&zone&~(N[a]|N[b])).bit_count()]+=1
    print("order",n,"Delta",delta,"adjacency masks",g)
    print("P1..P6",counts,"parked placement coverage",sum(bool(t) for t in T),
          "/",len(C),"parked history",hist,"unrestricted three-cop history",h3,
          "dominating triples",len(dom),"first",dom[0])
    print("stronger local certificate: tested",checked,"minimum replies",min_replies,
          "failures",len(failures),"first failures",failures[:4],
          "reply-size histogram on representative cop types",dict(sorted(missing.items())))
    if n==22:print("forced edges on 0-indexed nine neighbors of v:",f0)
    # Check every possible tie for maximum degree. This distinguishes
    # 'a maximum-degree vertex' from 'every maximum-degree vertex'.
    parked={}
    for v in range(n):
        if g[v].bit_count()!=delta:continue
        sizes=[]
        for q in components(g,allv^N[v]):
            if q==zone:sizes.append((q.bit_count(),True))
            else:
                _,relation,_=solve(g,2,q)
                sizes.append((q.bit_count(),all(relation)))
        parked[v]=sizes
    print("all maximum-degree vertices -> (residual component size, evades):",parked)
    print("parked relation SHA256 (uint32 LE in unordered pair order):",
          hashlib.sha256(b''.join(struct.pack('<I',t) for t in T)).hexdigest(),flush=True)
```
