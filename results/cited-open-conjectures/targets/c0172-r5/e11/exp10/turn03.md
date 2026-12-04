```python
from itertools import combinations as pairs0, product, accumulate
from functools import lru_cache, reduce
from operator import or_
from collections import Counter
import time, numpy as np
from pysat.solvers import Minisat22
start=time.monotonic()
P=lambda t:pairs0(t,2)
rim=(0,1,2,3,4,10,9,8,7,6,5,11,12)
ring=(4,10,9,14)
tri=list(pairs0(range(14),3)); idx={f:i for i,f in enumerate(tri)}
def ix(a,b,c):return idx[tuple(sorted((a,b,c)))]
@lru_cache(None)
def triang(g):
    if len(g)<3:return ((),)
    return tuple((ix(g[0],g[k],g[-1]),)+a+b for k in range(1,len(g)-1)
                 for a in triang(g[:k+1]) for b in triang(g[k:]))
F=[]
for d in range(3,14):
    for S in pairs0(range(13),d):
        names={rim[i] for i in S}
        if not (names&{1,2} and names&{6,7}):continue
        gs=[tuple(rim[i%13] for i in range(s,t+1)) for s,t in zip(S,S[1:]+(S[0]+13,))]
        hub=tuple(ix(13,g[0],g[-1]) for g in gs)
        F.extend(hub+sum(t,()) for t in product(*(triang(g) for g in gs)))
F=np.array(F,np.uint16); n=len(F); U=(1<<n)-1; wheel=n-1
def bits(x):return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def union(it):return reduce(or_,it,0)
present=np.zeros((len(tri),n),bool)
present[F,np.arange(n)[:,None]]=True
FB=[bits(z) for z in present];del present
EB=[[0]*14 for _ in range(14)]
for f,g in zip(tri,FB):
    for u,v in P(f):EB[u][v]|=g;EB[v][u]|=g
def eligible(f,s):return not (set(f)&({1,2,6,7} if s else {1,2,6,7,11,12}))
allowed=[[j for j,f in enumerate(tri) if FB[j] and eligible(f,s)] for s in (0,1)]
M=[np.isin(F,a).sum(axis=1) for a in allowed]
weights=[{m:bits(x==m) for m in set(map(int,x))} for x in M]
def weight(g,s):return sum((g&b).bit_count()<<m for m,b in weights[s].items())
def census():
    chord=np.zeros(n,np.uint64);klist=[]
    for i,j in P(range(10)):
        if (j==i+1 and i!=4) or not EB[i][j]:continue
        b=np.unpackbits(np.frombuffer(EB[i][j].to_bytes((n+7)//8,'little'),np.uint8),bitorder='little')[:n]
        chord|=b.astype(np.uint64)<<len(klist);klist.append(EB[i][j])
    h=Counter(chord.tolist()); w=Counter()
    for k,m in zip(chord.tolist(),M[0].tolist()):w[k]+=1<<m
    ct=mt=0
    for k,num in h.items():
        good=U^union(klist[j] for j in range(len(klist)) if k>>j&1)
        ct+=num*good.bit_count();mt+=w[k]*weight(good,1)
    return len(h),ct,mt
print("halves",n,"permitted face counts",[{m:b.bit_count() for m,b in sorted(x.items())} for x in weights],flush=True)
print("distinct chord sets, simple ordered core pairs, ordered marked instances",census(),flush=True)
V=[tuple(range(14)),tuple(i+(4 if i>=10 else 0) for i in range(14))]
cap=tuple((18,ring[i],ring[(i+1)%4]) for i in range(4))
W=tuple(tri[j] for j in F[wheel])
def adj(fs):
    N=[set() for _ in range(19)]
    for f in fs:
        for i,j in P(f):N[i].add(j);N[j].add(i)
    return N
def lift(f,s):return tuple(V[s][v] for v in f)
def instance(i,s):
    A=tuple(lift(tri[j],s) for j in F[i])
    D=tuple(lift(f,1-s) for f in W)
    N=adj(A+D+cap)
    marked=tuple(f for j,f in zip(F[i],A) if eligible(tri[j],s))+tuple(f for f,g in zip(D,W) if eligible(g,1-s))
    assert sum(map(len,N))==96 and N[18]==set(ring)
    return N,marked
C=range(4)
def lit(v,c):return 4*v+c+1
base=[[lit(v,c) for c in C] for v in range(19)]+[[-lit(v,c),-lit(v,d)] for v in range(19) for c,d in P(C)]+[[lit(4,0)]]
def solve(N,marked,strong):
    cl=base.copy()
    prot=set()
    for f in marked:
        prot.update(f)
        cl.extend([-lit(u,c),-lit(v,c)] for u,v in P(f) for c in C)
    for v,ns in enumerate(N):
        if not strong and v in prot:continue
        cl.extend([lit(u,c) for u in ns for c in C if c not in t] for t in pairs0(C,min(3,len(ns))-1))
    with Minisat22(bootstrap_with=cl) as z:
        if not z.solve():return
        model=set(z.get_model())
        col=tuple(next(c for c in C if lit(v,c) in model) for v in range(19))
    assert all(len({col[v] for v in f})==3 for f in marked)
    assert all((not strong and v in prot) or len({col[u] for u in ns})>=min(len(ns),3) for v,ns in enumerate(N))
    return col
def coverage(col,s):
    # Wheel and cap edges are fixed. Every other neighbor mask comes
    # from one variable half; bit i always denotes the same half throughout.
    X=adj(tuple(lift(f,1-s) for f in W)+cap)
    cv=[col[k] for k in V[s]]
    ans=U^union(FB[j] for j in allowed[s] if len({cv[k] for k in tri[j]})<3)
    for i,v in enumerate(V[s]):
        fixed={col[u] for u in X[v]}
        a,b,c,d=[U if t in fixed else union(EB[i][j] for j in range(14) if cv[j]==t) for t in C]
        ok=((a&b)&(c|d))|((c&d)&(a|b))
        if i in (11,12):
            u,w=(5,12) if i==11 else (11,0)
            if cv[u]!=cv[w]:ok|=U^union(EB[i][j] for j in range(14) if j not in (u,w))
        ans&=ok
    return ans
def allmarks(N,M):
    # A model covers precisely those masks for which every marked face
    # is rainbow and every deficient core vertex gets a missing-color tip.
    k=len(M); T=(1<<(1<<k))-1
    cols=[]
    for j in range(k):
        a=1<<j
        cols.append((T//((1<<a)+1))<<a)
    todo=T; nw=0
    while todo:
        mask=(todo&-todo).bit_length()-1
        col=solve(N,[f for j,f in enumerate(M) if mask>>j&1],False)
        if col is None:return mask,nw
        good=T
        for z,f in zip(cols,M):
            if len({col[v] for v in f})<3:good&=~z
        for v,ns in enumerate(N):
            if len({col[u] for u in ns})<min(3,len(ns)):
                good&=union(z for f,z in zip(M,cols) if v in f)
        assert good>>mask&1
        todo&=~good;nw+=1
    return None,nw
for s in (0,1):
    till=start+(139 if s==0 else 280)
    todo=U;fail=0;nw=0
    while todo and time.monotonic()<till-22:
        bit=todo&-todo;i=bit.bit_length()-1
        N,marked=instance(i,s); col=solve(N,marked,True)
        if col is None:fail|=bit;todo^=bit;continue
        cover=coverage(col,s)
        assert cover&bit
        todo&=~cover;nw+=1
    strong=U^(todo|fail)
    print("variable side",s,"strong pass, strong fail, unclassified, core witnesses",
          strong.bit_count(),fail.bit_count(),todo.bit_count(),nw,flush=True)
    ct=0;num=0;mult=1<<int(M[1-s][wheel]);dist=Counter()
    rem=fail
    while rem and time.monotonic()<till:
        bit=rem&-rem;rem^=bit;i=bit.bit_length()-1
        N,marked=instance(i,s)
        hit,j=allmarks(N,marked)
        if hit is not None:
            print("CANDIDATE",s,tuple(tri[k] for k in F[i]),W,[f for k,f in enumerate(marked) if hit>>k&1],flush=True);break
        ct+=1;num+=1<<len(marked);dist[j]+=1
    print("variable side",s,"total core pairs certified at every mask",strong.bit_count()+ct,
          "total marked instances certified",weight(strong,s)*mult+num,
          "fallback witness-count histogram",dict(sorted(dist.items())),flush=True)
```
