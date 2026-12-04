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
def formal_C(n,k):
    return C(n,k) if n>=0 else (-1)**k*C(k-n-1,k)

V=sp.symbols('a0 a1 a2 x0 x1 x2')
@lru_cache(None)
def pto(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return V[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    return sp.cancel((pto(edge(i,k))*pto(edge(j,l))+pto(edge(i,l))*pto(edge(j,k)))/pto((k,l)))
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
    if k>mask.bit_count():return ()
    return tuple(sum(z) for z in combinations([1<<i for i in range(mask.bit_length()) if mask>>i&1],k))

@lru_cache(maxsize=60000)
def perm(R,eligible,E,S):
    # Repeated-column Ferrers permanent / prod(E_i!), homogeneous degree S.
    # Given the two success sets, assignments left in groups 0 and 1 use
    # only columns {1,2} and {0,1}, respectively; group 2 fills the rest.
    if min((*R,*E,S))<0 or sum(R)!=sum(E):return ()
    r0,r1,r2=R; e0,e1,e2=E; g0,g1,_=eligible
    ans=Counter()
    for a in range(max(0,S-r1),min(r0,S,e0)+1):
        b=S-a
        if r1-b>e2:continue
        ways=0
        for i in range(r0-a+1):
            for j in range(b+1):
                n0=e0-a-j; n1=e1-i-b+j
                ways+=C(r0-a,i)*C(b,j)*C(r2,n0)*C(r2-n0,n1)
        if not ways:continue
        for u in range(max(0,a-r0+g0),min(g0,a)+1):
            for v in range(max(0,b-r1+g1),min(g1,b)+1):
                ans[u+v]+=ways*C(g0,u)*C(r0-g0,a-u)*C(g1,v)*C(r1-g1,b-v)
    return tuple(sorted(ans.items()))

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

@lru_cache(maxsize=12000)
def mix_group(full,Z,L,free,z,t,success_on_zero):
    choices=Counter()
    for zm in masks(Z,z):
        for tm in masks((full^L)&~zm,t):
            left=(free&~(zm|tm)).bit_count()
            forced=(free&zm).bit_count() if success_on_zero else 0
            choices[left,forced]+=1
    return tuple(choices.items())

def ferrers(cfg,h,marks,stats):
    sh,N,L,Z,W,full,K=cfg
    E=[N[i]+h[i-1]-h[(i+1)%3] for i in range(3)]
    base=[W[i]+L[i].bit_count()+N[i-1]-h[i] for i in range(3)]
    scalar=1; z=[0]*3; tchoices=[[(0,1)] for _ in range(3)]
    for i in (0,2):
        k=marks[i]
        if K[i] in 'FN':
            scalar*=C(base[i] if K[i]=='F' else W[i],k)
        elif K[i]=='R':
            assert not W[i]
            z[(i-1)%3]=k
        else:
            tchoices[i]=[(t,c) for t in range(min(k,(full[i]^L[i]).bit_count())+1)
                         if (c:=formal_C(base[i],k-t))]
    assert scalar
    free=(Z[0],L[1],0)
    hist=Counter(); signed=False; shapes=set(); symm=False
    for t0,c0 in tchoices[0]:
        for t2,c2 in tchoices[2]:
            t=(t0,0,t2)
            R=tuple(n-b-c for n,b,c in zip(N,z,t))
            E1=tuple(E[i]-z[i]-t[i-1] for i in range(3))
            S=N[0]+N[1]-h[1]-z[0]-z[1]
            mix=Counter({((),0):1})
            for i in range(3):
                choices=mix_group(full[i],Z[i],L[i],free[i],z[i],t[i],i!=2)
                new=Counter()
                for (u,n),v in mix.items():
                    for (s,m),w in choices:new[u+(s,),n+m]+=v*w
                mix=new
            for (u,forced),w in mix.items():
                term=perm(R,u,E1,S)
                if term:
                    shapes.add(t); symm |= len(mix)>1; signed |= c0*c2<0
                for y,v in term:
                    hist[W[1]+forced+y]+=v*w*scalar*c0*c2
    assert min(hist.values())>=0
    hist=+hist
    assert hist
    label=('signed shapes' if signed else 'positive shape mixture' if len(shapes)>1 else 'single shape')
    stats[label]+=1; stats['single shape with relevance of label symmetrization']+=int(symm and len(shapes)==1)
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
        orbit=len({tuple(sorted(edge(a+3*k,b+3*k) for a,b in s)) for k in range(3)})
        directions[category]+=orbit
        seen=set()
        for u in rng.sample(keys,min(120,len(keys))):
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
            expect=[P.get(root+b*U[j],0) for b in range(2*sum(p)+1)]
            actual=[0]*len(expect); actual[E[1]:E[1]+len(f)]=f
            assert actual==expect,(s,p,j,h,k,f,expect)
            assert all(b*b>=l*r for l,b,r in zip(f,f[1:],f[2:]))
            stats[category+' rows matched']+=1
            stats['positive-endpoint triples matched']+=max(0,len(f)-2)
print("Central support/directions counted with actual cyclic orbit sizes:",dict(directions))
print("Complete sampled rows: generalized Ferrers extraction vs independent Ptolemy:",dict(stats))
```
