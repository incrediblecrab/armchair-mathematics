```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
from random import Random
import sympy as sp

def edge(u,v): return tuple(sorted((u%9,v%9)))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b

seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
wings=[edge(3*i+1,3*i+3) for i in range(3)]
walk={edge(3*i+2-l,3*i+5-r):(i,l,r)
      for i in range(3) for l in (0,1) for r in (0,1)}
D=sorted(set(walk)|set(wings))
subs=[s for n in range(3,7) for s in combinations(D,n)
      if not any(cross(e,f) for e,f in combinations(s,2))
      and {walk[e][0] for e in s if e in walk}=={0,1,2}]
def canon(s):
    return min(tuple(sorted(edge(a+3*k,b+3*k) for a,b in s)) for k in range(3))
def C(n,k):return comb(n,k) if 0<=k<=n else 0

V=sp.symbols('a0 a1 a2 x0 x1 x2')
@lru_cache(None)
def pto(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return V[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    return sp.cancel((pto(edge(i,k))*pto(edge(j,l))+pto(edge(i,l))*pto(edge(j,k)))/pto((k,l))
rad=48; U=[rad**v for v in range(6)]
@lru_cache(None)
def terms(e):
    n,d=sp.fraction(pto(e))
    assert d==sp.prod(t for t,f in zip(V,seed) if cross(e,f))
    return tuple((sum(a*b for a,b in zip(u,U)),int(c)) for u,c in sp.Poly(n,*V).terms())
def direct(s,p):
    assert 2*sum(p)+2<rad
    out={0:1}
    for e,m in zip(s,p):
        for _ in range(m):
            q=defaultdict(int)
            for u,v in out.items():
                for h,b in terms(e):q[u+h]+=b*v
            out=q
    return out

@lru_cache(None)
def masks(mask,k):
    return tuple(sum(z) for z in combinations([1<<i for i in range(mask.bit_length()) if mask>>i&1],k))

# Coefficients in y of the degree-S component of the per-copy Ferrers
# success enumerator after assigning y to every eligible success variable.
@lru_cache(maxsize=24000)
def perm(R,eligible,E,S):
    out=Counter()
    if min((*E,S))<0 or sum(R)!=sum(E):return ()
    dp={(0,0,0,0):1}
    level=0
    for i in range(3):
        for l in range(R[i]):
            nd=defaultdict(int)
            for (a,b,t,y),v in dp.items():
                for j,cap in enumerate(E):
                    if (a,b,level-a-b)[j]>=cap:continue
                    ok=(i==0 and j==0) or (i==1 and j!=2)
                    if t+ok>S or t+ok+sum(R)-level-1<S:continue
                    nd[a+(j==0),b+(j==1),t+ok,y+(ok and l<eligible[i])]+=v
            dp=nd;level+=1
    for (a,b,t,y),v in dp.items():
        assert (a,b)==E[:2] and t==S
        out[y]+=v
    return tuple(sorted(out.items()))

def setup(s,p,free):
    shift=(free-1)%3
    Z=[0]*3; L=[0]*3; N=[0]*3; W=[0]*3
    for e,n in zip(s,p):
        if e in wings: W[(wings.index(e)-shift)%3]+=n;continue
        i,l,r=walk[e]; i=(i-shift)%3
        mask=((1<<n)-1)<<N[i]; N[i]+=n
        if l:L[i]|=mask
        if r:Z[i]|=mask
    full=[(1<<n)-1 for n in N]
    K=['F' if L[i]==full[i] and Z[i-1]==full[i-1] else
       'N' if not (L[i] or Z[i-1]) else 'L' if L[i] else 'R' for i in range(3)]
    assert all(Z[i-1]==full[i-1] for i in range(3) if K[i]=='L')
    return shift,N,L,Z,W,full,K

def ferrers(cfg,h,marks,stats):
    sh,N,L,Z,W,full,K=cfg
    E=[N[i]+h[i-1]-h[(i+1)%3] for i in range(3)]
    base=[W[i]+L[i].bit_count()+N[i-1]-h[i] for i in range(3)]
    scalar=1; z=[0]*3; t=[0]*3
    for i in (0,2):
        k=marks[i]
        if K[i] in 'FN':
            o=base[i] if K[i]=='F' else W[i]
            scalar*=C(o,k)
        elif K[i]=='R':
            assert not W[i]
            z[(i-1)%3]=k
        elif k:
            if base[i]!=0:return None
            t[i]=k
    assert scalar
    free=(Z[0],L[1],0)
    # Force subsets of eligible labeled copies. Average canonical deletions
    # over label permutations *before* specializing free success variables;
    # scalar multiples of their separate specializations need not interlace.
    mix=Counter({((),0):1})
    for i in range(3):
        choices=Counter()
        for zm in masks(Z[i],z[i]):
            for tm in masks((full[i]^L[i])&~zm,t[i]):
                rem=(free[i]&~(zm|tm)).bit_count()
                forced=(free[i]&zm).bit_count() if i in (0,1) else 0
                choices[rem,forced]+=1
        new=Counter()
        for (u,n),v in mix.items():
            for (s,m),w in choices.items():new[u+(s,),n+m]+=v*w
        mix=new
    if len(mix)>1:stats['rows requiring label symmetrization']+=1
    if any(t):stats['rows deleting forced length-two walks']+=1
    if any(z[i] and t[i] for i in range(3)):stats['rows with both deletion types in same group']+=1
    R=tuple(n-b-c for n,b,c in zip(N,z,t))
    E1=tuple(E[i]-z[i]-t[i-1] for i in range(3))
    S=N[0]+N[1]-h[1]-z[0]-z[1]
    hist=Counter()
    for (u,forced),w in mix.items():
        for y,v in perm(R,u,E1,S):
            hist[W[1]+forced+y]+=v*w*scalar
    assert hist
    return [sum(n*C(y,k) for y,n in hist.items()) for k in range(max(hist)+1)]

rng=Random(702311); stats=Counter(); directions=Counter()
for s in subs:
    if canon(s)!=s:continue
    p=tuple(1+(2*i+1)%3 for i,e in enumerate(s))
    if sum(p)<9:p=(p[0]+9-sum(p),*p[1:])
    P=direct(s,p); keys=list(P)
    for j in range(3):
        cfg=setup(s,p,j)
        sh,N,L,Z,W,full,K=cfg
        category=('constant free' if K[1] in 'FN' else
                  'right-only fixed' if 'L' not in (K[0],K[2]) else
                  'layer-dependent')
        directions[category]+=1
        seen=set()
        for u in rng.sample(keys,min(100,len(keys))):
            a=tuple(u//b%rad for b in U); root=u-a[j]*U[j]
            if root in seen:continue
            seen.add(root)
            h=tuple(a[3+(sh+i)%3] for i in range(3))
            E=tuple(N[i]+h[i-1]-h[(i+1)%3] for i in range(3))
            k=tuple(a[(sh+i)%3]-E[i] for i in range(3))
            if category=='constant free':
                o=W[1]+(N[1]+N[0]-h[1] if K[1]=='F' else 0)
                c=P[root+E[1]*U[j]]
                f=[c*C(o,q) for q in range(o+1)]
            else:
                f=ferrers(cfg,h,k,stats)
                if f is None:
                    assert category=='layer-dependent'
                    stats['unsupported sampled rows']+=1
                    continue
            expect=[P.get(root+b*U[j],0) for b in range(2*sum(p)+1)]
            actual=[0]*len(expect); actual[E[1]:E[1]+len(f)]=f
            assert actual==expect,(s,p,j,h,k,f,expect)
            stats[category+' rows matched']+=1
            stats['positive-endpoint triples matched']+=max(0,len(f)-2)
print("All-turn support/directions, undoing the free rotation action:",
      {k:v*3 for k,v in directions.items()})
print("Complete sampled Laurent rows vs label-symmetrized Ferrers permanents:",dict(stats))
```
