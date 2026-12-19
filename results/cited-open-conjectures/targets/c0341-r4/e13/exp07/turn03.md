```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from time import monotonic
from shutil import which

start=monotonic()
H=[]; n=4
for w in (0,1):
    x=w+2
    a,b,y,c,d,z=range(n,n+6); n+=6
    A=[a,*range(n,n+10),b]; n+=10
    B=[c,*range(n,n+10),d]; n+=10
    Z=[z,*range(n,n+6),w]; n+=6
    H += [[x]+A,[y]+A,[y]+B,[z]+B,[x,a,y,c]+Z+[(w+1)%4],[x,b,y,d]+Z+[(w-1)%4]]
def incid(F):
    E=defaultdict(list)
    for f,C in enumerate(F):
        for i,u in enumerate(C):
            v=C[(i+1)%13]
            E[min(u,v),max(u,v)].append(f)
    assert all(len(q)==2 for q in E.values())
    return E
E=incid(H)
def other(f,u,v):
    a,b=E[min(u,v),max(u,v)]
    assert f in (a,b)
    return b if f==a else a
def autom(g,s,t):
    todo=[0]; sf={0:(g,s,t)}; V={}
    for f in todo:
        g,s,t=sf[f]; C=H[f]; B=H[g]
        for i,u in enumerate(C):
            v=C[(i+1)%13]; x=B[(s+t*i)%13]; y=B[(s+t*(i+1))%13]
            if V.setdefault(u,x)!=x:return
            a=other(f,u,v); b=other(g,x,y)
            j,k=H[a].index(u),H[b].index(x)
            h=1 if H[a][(j+1)%13]==v else -1
            q=h*(1 if H[b][(k+1)%13]==y else -1)
            im=(b,(k-q*j)%13,q)
            if a not in sf:sf[a]=im;todo.append(a)
            elif sf[a]!=im:return
    assert len(set(V.values()))==68 and len(sf)==12
    return tuple(sf[i] for i in range(12))
autos=[p for g,s,t in product(range(12),range(13),(-1,1)) if (p:=autom(g,s,t))]
print("face-system automorphisms",len(autos),flush=True)
for p in autos:print(p)
N=[0]*68
for u,v in E:N[u]|=1<<v;N[v]|=1<<u
@lru_cache(None)
def alpha(S):
    if not S:return 0
    T=S; h=-1
    while T:
        b=T&-T;T-=b;q=N[b.bit_length()-1]&S;d=q.bit_count()
        if d<2:return 1+alpha(S^q^b)
        if d>h:h=d;a=b;A=q
    return max(alpha(S^a),1+alpha(S^a^A))
ms=[m for m in range(1<<13) if not m & ((m<<1)|(m>>12))]
wt=[m.bit_count() for m in ms]
index={m:i for i,m in enumerate(ms)}
table=[]
for C in H:
    inner=(1<<68)-1-sum(1<<v for v in C)
    row=[]
    for m in ms:
        S=inner
        for j,u in enumerate(C):
            if (m>>j)&1:S &= ~N[u]
        row.append(alpha(S))
    table.append(row)
perms={(s,t):[index[sum(1<<((s+t*j)%13) for j in range(13) if m>>j&1)] for m in ms]
       for s,t in product(range(13),(-1,1))}
def orbit(f,g,s,t):
    out=set()
    for P,Q in product(autos,repeat=2):
        a,b,e=P[f]; c,d,h=Q[g]; q=e*t*h; z=(b+e*s-q*d)%13
        out.update(((a,c,z,q),(c,a,(-q*z)%13,q)))
    return out
seen=set(); reps=[]; totals=Counter(); orbits=Counter()
for D in product(range(12),range(12),range(13),(-1,1)):
    if D in seen:continue
    O=orbit(*D);assert D==min(O) and not O&seen
    seen.update(O)
    f,g,s,t=D
    A=max(table[f][j]+table[g][i]+wt[i] for i,j in enumerate(perms[s,t]))
    totals[A]+=len(O);orbits[A]+=1
    if A==56:reps.append(D)
print("independent rim masks",len(ms),"labeled alpha",sorted(totals.items()),
      "embedded marked-seam orbits",sorted(orbits.items()),flush=True)
print("alpha=56 orbit reps by first face",sorted(Counter(x[0] for x in reps).items()))
def double(f,g,s,t):
    mp={v:H[f][(s+t*i)%13] for i,v in enumerate(H[g])}
    mp.update((v,i+68) for i,v in enumerate(sorted(set(range(68))-mp.keys())))
    return [c[:] for i,c in enumerate(H) if i!=f]+[[mp[v] for v in c] for i,c in enumerate(H) if i!=g]
def numsigns(F):
    M=Counter(tuple(sorted(q)) for q in incid(F).values())
    G=[[] for C in F]
    for (f,g),w in M.items():
        if w>=3:G[f].append(g);G[g].append(f)
    seen={}; bal=[]
    for f in range(len(F)):
        if f in seen:continue
        L=[f];seen[f]=1
        for u in L:
            for v in G[u]:
                if v not in seen:seen[v]=-seen[u];L.append(v)
                elif seen[u]==seen[v]:return (0,0)
        bal.append(sum(seen[u] for u in L))
    cnt=Counter({0:1})
    for x in bal:
        old=cnt;cnt=Counter()
        for i,k in old.items():cnt[i+x]+=k;cnt[i-x]+=k
    return len(bal),cnt[0]//2
hist=Counter(numsigns(double(*D)) for D in reps)
print("seed dual (free sign components, balanced signings up to reversal):",sorted(hist.items()))
# Unscaled common branch palette: one universal color, one private color per
# branch vertex, and one color per unordered pair. This needs overlap 2/11.
from itertools import combinations
B=[{0,1+i} for i in range(4)]
for c,(i,j) in enumerate(combinations(range(4),2),5):B[i].add(c);B[j].add(c)
print("branch palette",list(map(sorted,B)),"sizes",list(map(len,B)),
      "intersections",[len(x&y) for x,y in combinations(B,2)])
print("compiler",which("g++") or which("clang++"),"seconds",round(monotonic()-start,2))
```
