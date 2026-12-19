```python
from collections import Counter, defaultdict, deque
from functools import cache, lru_cache
from itertools import combinations
from fractions import Fraction
import sympy as sp

# No degree cutoff: reconstruct one compatible labeled realization of EVERY
# minimal nonsplit for this A6 seed, including all 12,596 above degree eight.
T=((0,2),(0,3),(0,4),(0,5),(0,7),(5,7))
n=6
bd={(0,8)}|{(i,i+1) for i in range(8)}
@cache
def tris(a,b):
    if b-a<=2:return ((),)
    return tuple(tuple(sorted(L+R+tuple(x for x in ((a,k),(k,b)) if x[1]-x[0]>1)))
                 for k in range(a+1,b) for L in tris(a,k) for R in tris(k,b))
U=tris(0,8)
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
B=sp.zeros(n);nodes=[]
for a,b,c in combinations(range(9),3):
    F=((a,b),(b,c),(a,c))
    if not all(x in bd or x in T for x in F):continue
    nodes.append(tuple(T.index(x) for x in F if x in T))
    for x,y in zip(F,F[1:]+F[:1]):
        if x in T and y in T:
            i,j=T.index(x),T.index(y);B[i,j]+=1;B[j,i]-=1
root=next(i for i,nd in enumerate(nodes) if len(nd)==3)
nodes=[nd for i,nd in enumerate(nodes) if i!=root]+[nodes[root]]
inc={i:[k for k,nd in enumerate(nodes) if i in nd] for i in range(n)}
parent={n:-1};arm={};pe={};Q=deque([n])
while Q:
    u=Q.popleft()
    for e in nodes[u]:
        v=next(x for x in inc[e] if x!=u)
        if v not in parent:
            parent[v]=u;pe[v]=e;arm[v]=e if u==n else arm[u];Q.append(v)
length=Counter(arm.values())
A=sp.Matrix([[(1 if length[arm[i]]==1 else -1)*
              ((1 if e==pe[i] else -1) if e in nodes[i] else 0)
              for e in range(n)] for i in range(n)])
I=B.inv();W=A*I
V=[tuple(map(int,I[:,j])) for j in range(n)]
base=64
pack=lambda h:sum(a*base**i for i,a in enumerate(h))
unpack=lambda h:tuple(h//base**i%base for i in range(n))
bits=lambda m:tuple((m>>i)&1 for i in range(n))
wt=[pack(bits(m)) for m in range(1<<n)]
vs=list(map(pack,V))
X=sorted(set(x for F in U for x in F)-set(T))
E={x:{bits(1<<j):1} for j,x in enumerate(T)}
E.update({x:{(0,)*n:1} for x in bd})
def ex(x):
    if x not in E:
        a,c=x;j,(b,d)=next((j,y) for j,y in enumerate(T) if cross(x,y))
        q=lambda i,k:tuple(sorted((i,k)))
        D=Counter()
        for u,v in [(q(a,b),q(c,d)),(q(a,d),q(b,c))]:
            for f,s in ex(u).items():
                for g,t in ex(v).items():
                    D[tuple(f[i]+g[i]-(i==j) for i in range(n))]+=s*t
        E[x]=D
    return E[x]
masks=[];gs=[]
for x in X:
    P=ex(x);assert set(P.values())=={1}
    ht=[tuple(map(int,I*sp.Matrix(k))) for k in P]
    lo=tuple(map(min,zip(*ht)));gs.append(tuple(map(int,B*sp.Matrix(lo))))
    S=set()
    for h in ht:
        dv=tuple(a-b for a,b in zip(h,lo));assert set(dv)<={0,1}
        S.add(sum(z<<i for i,z in enumerate(dv)))
    masks.append(S)
G={};special=None;H={}
ui=[tuple(X.index(x) for x in F if x in X) for F in U]
opt={}
for m in range(1,1<<n):
    deg=[sum(m>>e&1 for e in nd) for nd in nodes]
    if max(deg)>2 or deg.count(1)!=2:continue
    f=list(map(int,A*sp.Matrix(bits(m))));ends=[i for i in range(n) if f[i]]
    if len(ends)==1:ends.append(n);f.append(-f[ends[0]])
    i,j=ends
    if f[i]==f[j]:assert special is None;special=(i,j,m)
    else:G[i,j]=(m,f[i]);G[j,i]=(m,f[j])
    for s in (-1,1):
        for u,F in enumerate(ui):
            opts=[(len(masks[i]),i,a.bit_count(),a) for i in F for a in masks[i]
                  if a&m==(0 if s==1 else m) and a^m in masks[i]]
            if opts:
                _,i,_,a=min(opts);opt[s*m,u]=(i,wt[a])
    H[m]=sum(1<<u for u in range(len(U)) if (m,u) in opt)
full=(1<<len(U))-1
@cache
def dist(b,k):
    if not k:return ((),) if not b else ()
    return tuple((i,)+r for i in range(b+1) for r in dist(b-i,k-1))
def flows(N,supply):
    assert sum(supply[x] for x in N)==0
    def walk(active,b,need,arcs,host):
        if not active:
            yield arcs,host
            return
        for x in active:
            if x in need or b[x]<0:continue
            rem=tuple(y for y in active if y!=x)
            dest=tuple(y for y in rem if (x,y) in G)
            for fs in dist(b[x],len(dest)):
                nb=b.copy();pred=set();new=[];hh=host
                for y,k in zip(dest,fs):
                    if k:
                        m,sg=G[x,y];pred.add(y);nb[y]+=k
                        new.append((x,y,m*sg,k));hh&=H[m]
                if not hh:continue
                nn=(need|{y for y in rem if y<x})-pred
                if any(not any((y,z) in G for z in rem if z!=y) for y in nn):continue
                yield from walk(rem,nb,nn,arcs+tuple(new),hh)
    return walk(tuple(sorted(N)),supply,set(),(),full)

u,v,exc=special
rows=defaultdict(set);sols=Counter();longsel=None
for j in range(n):
    w=tuple(int(x) for x in W[:,j])
    for cut in range(1,1<<n):
        if not (cut>>u&1 and cut>>v&1):continue
        C=tuple(i for i in range(n) if cut>>i&1)
        k=sum(w[i] for i in C)
        if not k%2:continue
        O=tuple(i for i in range(n+1) if i not in C)
        b=[2*a for a in w]+[0];b[u]-=k;b[v]-=k;b[n]=-sum(b[i] for i in O if i<n)
        outside=list(flows(O,b))
        if not outside:continue
        for aa,hh in flows(C,b):
            seen={u,v}
            for _ in C:
                for x,y,_,_ in aa:
                    if x in seen or y in seen:seen.update((x,y))
            if len(seen)!=len(C):continue
            for ab,hb in outside:
                hosts=hh&hb&H[exc]
                if not hosts:continue
                L=tuple(sorted([exc*(1 if k>0 else -1)]*abs(k)+
                               [m for x,y,m,f in aa+ab for _ in range(f)]))
                assert sum((1 if m>0 else -1)*wt[abs(m)] for m in L)==2*vs[j]
                q=(hosts&-hosts).bit_length()-1
                choices=[opt[m,q] for m in L]
                xs=tuple(sorted(i for i,a in choices));h=sum(a for i,a in choices)+vs[j]
                rows[xs].add((j,h));sols[j,len(L)]+=1
                if longsel is None or len(L)>len(longsel[0]):longsel=(L,U[q],xs,j,h)
assert [sum(c for (i,d),c in sols.items() if j==i) for j in range(n)]==[2409,140,277,700,5456,5456]
print("realized lists",sum(sols.values()),"distinct monomials",len(rows),
      "distinct full triples",sum(map(len,rows.values())),flush=True)

# Exact meet-in-the-middle coefficient extraction; each half is at most
# nine factors. Cache half-polynomials, not full six-dimensional arrays.
steps=[tuple(wt[a] for a in S) for S in masks]
@lru_cache(maxsize=160)
def pol(xs):
    if not xs:return {0:1}
    D=defaultdict(int)
    for k,c in pol(xs[:-1]).items():
        for w in steps[xs[-1]]:D[k+w]+=c
    return D
def halves(xs):
    # Keep copies of a host on the same side where possible.
    k=len(xs)//2
    P,Q=pol(xs[:k]),pol(xs[k:])
    return (P,Q) if len(P)<=len(Q) else (Q,P)
def coeffs(P,Q,h,v):
    a=b=c=0
    for t,f in P.items():
        z=h-t
        a+=f*Q.get(z-v,0);b+=f*Q.get(z,0);c+=f*Q.get(z+v,0)
    return a,b,c
def desc(xs,j,h,tr):
    z=B*sp.Matrix(unpack(h))+sum((sp.Matrix(gs[i]) for i in xs),sp.zeros(n,1))
    return (T[j],tuple(sorted(Counter(X[i] for i in xs).items())),tuple(map(int,z)),tr)
cnt=Counter();best={};glob=None;fail=0
for xs,J in sorted(rows.items()):
    P,Q=halves(xs)
    for j,h in sorted(J):
        l,m,r=coeffs(P,Q,h,vs[j]);assert l*r>0
        if m*m<l*r:
            fail+=1
            if fail<=3:print("COUNTEREXAMPLE",desc(xs,j,h,(l,m,r)),flush=True)
        cnt[len(xs)]+=1
        z=(Fraction(m*m,l*r),xs,j,h,(l,m,r))
        if len(xs) not in best or z<best[len(xs)]:best[len(xs)]=z
        if glob is None or z<glob:glob=z
print("distinct coefficient tests by degree",sorted(cnt.items()),"failures",fail)
print("minimum by degree",[(d,str(z[0])) for d,z in sorted(best.items())])
for z in [glob,best[17]]:
    ratio,xs,j,h,tr=z
    print("minimum",ratio,desc(xs,j,h,tr))
L,F,xs,j,h=longsel
P,Q=halves(xs)
print("explicit maximal-degree deficient fiber","target",F,"signed masks",L,
      "full Laurent result",desc(xs,j,h,coeffs(P,Q,h,vs[j])))
```
