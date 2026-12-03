```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd,isqrt

hosts=[
((1,0,0),(0,1,0),(1,2,3),(1,1,0),(0,0,1),(1,0,-1),(1,2,1),(1,1,1),(0,1,1)),
((1,-1,2),(1,0,0),(0,1,0),(1,1,2),(0,0,1),(1,0,1),(0,1,1),(1,1,1),(1,-1,0)),
((2,1,3),(1,0,0),(0,1,0),(0,0,1),(2,1,1),(1,1,0),(1,0,1),(0,1,-1),(1,1,1)),
((1,0,0),(0,1,0),(2,1,3),(0,0,1),(1,1,1),(1,0,1),(0,1,-1),(2,1,1),(1,1,0)),
((1,0,0),(2,2,3),(0,1,0),(0,0,1),(1,2,2),(1,0,1),(1,1,2),(0,1,1),(1,1,1))]
def cross(x,y):
    return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
def dot(x,y):return sum(i*j for i,j in zip(x,y))
def prim(v):
    g=gcd(*v)
    if v<(0,)*len(v):g=-g
    return tuple(i//g for i in v) if g else tuple(v)
INF="infinity"
GEN="generic"
ALL=None
@lru_cache(None)
def roots2(c,b,a):
    if a==b==c==0:return ALL
    roots=set()
    if not a:
        roots.add(INF)
        if b:roots.add(prim((c,b)))
    else:
        d=b*b-4*a*c
        if d>=0:
            s=isqrt(d)
            if s*s==d:roots.update((prim((b-s,2*a)),prim((b+s,2*a))))
            else:roots.add(prim((c,b,a)))
    return frozenset(roots)
def inc(P,l):
    a,b=dot(P[0],l),dot(P[1],l)
    if not(a or b):return ALL
    return frozenset((prim((a,b)) if b else INF,))
def det(V,W,Q):
    v,s=V;w,t=W
    return roots2(dot(cross(v,w),Q),dot(cross(v,t),Q)+dot(cross(s,w),Q),dot(cross(s,t),Q))
def bitindices(m):
    while m:
        b=m&-m;m-=b
        yield b.bit_length()-1

def search(A):
    pencil={prim(cross(r,A[8])) for r in A[:8]}
    S=sorted({prim(cross(r,s)) for r,s in combinations(A[:8],2)}-pencil)
    assert len(S)==11
    masks={l:sum(1<<j for j in range(8) if not dot(A[j],l)) for l in S}
    m=max(S,key=lambda l:(masks[l].bit_count(),masks[l]))
    b=list(bitindices(masks[m]));U=A[b[0]],A[b[1]]
    # P[0] is the anchor; every other candidate belongs to a distinct
    # (owned secant, ray-center) pair. Same-secants are mutually exclusive.
    P=[U];owner=[m]; forbid=[[inc(U,l) for l in pencil|set(S)-{m}]]
    for n in S:
        if n==m:continue
        for j in bitindices(511^(masks[m]|masks[n])):
            v=tuple(cross(n,cross(u,A[j])) for u in U)
            zz=[inc(v,l) for l in pencil|set(S)-{n}]
            if ALL not in zz:
                P.append(v);owner.append(n);forbid.append(zz)
    N=len(P)
    edges={(i,j):[det(P[i],P[j],q) for q in A] for i,j in combinations(range(N),2) if owner[i]!=owner[j]}
    # Partition by the complete zero pattern of all vertex and edge tests.
    atoms={INF}
    for zs in list(edges.values())+forbid:
        for z in zs:
            if z is not ALL:atoms.update(z)
    stats=Counter(); covered=Counter(); maximum=-1; witness=None
    for atom in [GEN,*atoms]:
        def hit(z):return z is ALL or atom in z
        if any(map(hit,forbid[0])):continue
        mult=2 if isinstance(atom,tuple) and len(atom)==3 else 1
        allowed=sum(1<<i for i in range(N) if not any(map(hit,forbid[i])))
        adj=[0]*N;colour=[[0]*N for _ in P]
        for (i,j),zs in edges.items():
            if allowed>>i&allowed>>j&1:
                c=[k for k,z in enumerate(zs) if hit(z)]
                if len(c)==1:
                    adj[i]|=1<<j;adj[j]|=1<<i
                    colour[i][j]=colour[j][i]=(1<<c[0])&255
        classes=[sum(1<<i for i in range(1,N) if owner[i]==l) for l in S if l!=m]
        local=Counter()
        def visit(remaining,ok,chosen,colors):
            nonlocal maximum,witness
            if not remaining:
                n=colors.bit_count();local[n]+=1
                if n>maximum:
                    maximum=n;witness=(atom,chosen,colors)
                return
            k=min(range(len(remaining)),key=lambda i:(remaining[i]&ok).bit_count())
            others=remaining[:k]+remaining[k+1:]
            for j in bitindices(remaining[k]&ok):
                nc=colors
                for i in chosen:nc|=colour[i][j]
                visit(others,ok&adj[j],chosen+(j,),nc)
        visit(classes,allowed&adj[0],(0,),0)
        stats[max(local,default=-1)]+=mult
        for k,v in local.items():covered[k]+=v*mult
        if atom==GEN:print("  generic completion counts by unsafe reds",sorted(local.items()))
    print("  secant mask, vertex functions, strata by maximal unsafe reds, completion/stratum counts",
          masks[m],N-1,sorted(stats.items()),sorted(covered.items()),flush=True)
    if maximum==8:print("  SURVIVOR (root, chosen, mask), parameterized points",witness,[P[i] for i in witness[1]])
    return maximum
print("five red+p hosts, including the entire real projective anchor line on each:")
print("maximal unsafe reds, need eight:",[search(A) for A in hosts])
```
