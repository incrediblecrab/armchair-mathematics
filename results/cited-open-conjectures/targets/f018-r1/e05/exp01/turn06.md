```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb, factorial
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

# In group i, A is the left-ineligible set, B the right-eligible set.
# A\B and B\A cannot both occur: the corresponding diagonals cross.
def structure(s,p):
    N=[0]*3; A=[0]*3; B=[0]*3; I=[0]*3; W=[0]*3
    for e,n in zip(s,p):
        if e in wings: W[wings.index(e)]+=n; continue
        i,l,r=walk[e]; N[i]+=n; A[i]+=(1-l)*n; B[i]+=r*n; I[i]+=(1-l)*r*n
    assert I==list(map(min,A,B))
    K=['F' if A[i]==0 and B[i-1]==N[i-1] else
       'N' if A[i]==N[i] and not B[i-1] else
       'R' if A[i]==N[i] else 'L' for i in range(3)]
    assert all(B[i-1]==N[i-1] for i in range(3) if K[i]=='L')
    col=[i for i in range(3) if 0<A[i]<N[i] and 0<B[i]<N[i]]
    assert len(col)<=1
    return N,A,B,W,K,col

def classification(s,p,j):
    N,A,B,W,K,col=structure(s,p)
    if K[j] in 'FN' or all(K[i]!='L' for i in range(3) if i!=j): return 'old Ferrers/constant'
    if not col: return 'old separable path'
    return ('collision at free right' if (col[0]+1)%3==j else 'delete fixed right')
print("All 756 central support/directions:",dict(Counter(
    classification(s,(1,)*len(s),j) for s in subs for j in range(3))))

def C(n,k): return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def rec(n): return Q(1,factorial(n)) if n>=0 else Q(0)
@lru_cache(None)
def sample(N,m,t):
    if not 0<=t<=N: return ()
    return tuple((u,Q(C(m,u)*C(N-m,t-u),C(N,t)))
                 for u in range(max(0,t-N+m),min(t,m)+1))
@lru_cache(None)
def law(N,A,B,k,t):
    # Delete k uniform B copies as forced zeros; sample t remaining twos.
    if not 0<=t<=N-k:return ()
    if k==0 or B<=A: return sample(N-k,A-k,t)
    # A subset B: first count twos among the B-k survivors, then among
    # the original A. Given s surviving B twos, their s labels are uniform in B.
    out=defaultdict(Q)
    for s,w in sample(N-k,B-k,t):
        for u,v in sample(B,A,s): out[u]+=w*v
    return tuple(sorted(out.items()))

def lc(a):
    s=[i for i,x in enumerate(a) if x]
    return (not s or s[-1]-s[0]+1==len(s)) and all(y*y>=x*z for x,y,z in zip(a,a[1:],a[2:]))

def kernel(s,p,h,marks,j,stats):
    N,A,B,W,K,col=structure(s,p)
    assert col and K[j] in 'LR' and K[(col[0]+1)%3]=='R'
    assert j!=(col[0]+1)%3
    d=[N[i-1]-h[i] for i in range(3)]
    base=[W[i]+N[i]+d[i]-A[i] for i in range(3)]
    deleted=[0]*3; mult=1
    for v in range(3):
        if v==j: continue
        if K[v]=='R':
            g=(v-1)%3
            deleted[g]=marks[v]; mult*=C(B[g],deleted[g])
        elif K[v] in 'FN':
            o=W[v]+(N[v]+d[v] if K[v]=='F' else 0)
            mult*=C(o,marks[v])
    if not mult: return []
    nr=[n-k for n,k in zip(N,deleted)]
    dd=[nr[i-1]-h[i] for i in range(3)]
    rev=K[j]=='R'
    ids=[(j-1-i if rev else j+i)%3 for i in range(3)]
    verts=[(i+int(rev))%3 for i in ids]
    R=[nr[i] for i in ids]
    d0,d1,d2=[-dd[v] if rev else dd[v] for v in verts]
    def weight(i,t):
        v=verts[i]
        if K[v]!='L':return Q(1)
        T=t-dd[v] if rev else t
        return sum(w*C(base[v]+u,marks[v])
                   for u,w in law(N[v],A[v],B[v],deleted[v],T))
    us=range(max(0,-d1),R[1]+1); vs=range(max(0,-d2),R[2]+1)
    f={u:weight(1,u)*rec(u) for u in us}
    g={v:weight(2,v)*rec(v)*rec(d2+v) for v in vs}
    assert lc(list(f.values())) and lc(list(g.values()))
    diag=[]
    for t in range(R[0]+1):
        diag.append(rec(d0+t)*sum(
            C(R[0]-t,d1+u)*fu*sum(rec(R[1]-d2-u-v)*gv*rec(R[2]-d0-v-t)
                                    for v,gv in g.items())
            for u,fu in f.items()))
    assert lc(diag)
    hist=defaultdict(Q)
    for t,z in enumerate(diag):
        if not z:continue
        if rev:
            i=ids[0]
            assert not deleted[i]
            pairs=sample(N[i],B[i],t); b=W[j]
        else:
            i=j
            pairs=law(N[i],A[i],B[i],deleted[i],t); b=base[i]
        for u,w in pairs:
            assert b+u>=0
            hist[b+u]+=mult*factorial(R[1])*factorial(R[2])*C(R[0],t)*z*w
    assert all(v.denominator==1 for v in hist.values())
    top=max(hist,default=-1)
    assert lc([hist.get(i,0) for i in range(top+1)])
    ans=[sum(int(v)*C(i,q) for i,v in hist.items()) for q in range(top+1)]
    assert lc(ans)
    i=col[0]
    stats['A strictly inside B' if A[i]<B[i] else
          'B strictly inside A' if B[i]<A[i] else 'A equals B']+=1
    stats['nonzero forced collision deletions']+=int(deleted[i]>0)
    stats['positive-endpoint triples']+=max(0,len(ans)-2)
    return ans

S=sp.symbols('a0 a1 a2 x0 x1 x2')
@lru_cache(None)
def pto(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return S[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    return sp.cancel((pto(edge(i,k))*pto(edge(j,l))+pto(edge(i,l))*pto(edge(j,k)))/pto((k,l)))
rad=64; U=[rad**v for v in range(6)]
@lru_cache(None)
def terms(e):
    n,d=sp.fraction(pto(e))
    assert d==sp.prod(t for t,f in zip(S,seed) if cross(e,f))
    return tuple((sum(a*b for a,b in zip(u,U)),int(c)) for u,c in sp.Poly(n,*S).terms())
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

rng=Random(601913); stats=Counter()
def canonical(s):
    return min(tuple(sorted(edge(a+3*k,b+3*k) for a,b in s)) for k in range(3))
for s in subs:
    if canonical(s)!=s:continue
    targets=[j for j in range(3) if classification(s,(1,)*len(s),j)=='delete fixed right']
    if not targets:continue
    p=tuple(1+(2*i+1)%3 for i in range(len(s)))
    if sum(p)<9:p=(p[0]+9-sum(p),*p[1:])
    N,A,B,W,K,col=structure(s,p)
    P=direct(s,p);keys=list(P)
    for j in targets:
        seen=set()
        for u in rng.sample(keys,min(200,len(keys))):
            a=tuple(u//v%rad for v in U); h=a[3:]
            E=tuple(N[i]+h[i-1]-h[(i+1)%3] for i in range(3))
            k=tuple(aa-e for aa,e in zip(a,E)); root=u-a[j]*U[j]
            if root in seen:continue
            seen.add(root)
            f=kernel(s,p,h,k,j,stats)
            expect=[P.get(root+b*U[j],0) for b in range(2*sum(p)+1)]
            actual=[0]*len(expect); actual[E[j]:E[j]+len(f)]=f
            assert actual==expect,(s,p,j,h,k,E,f,expect)
        stats['directions']+=1
    stats['products']+=1
print("Nested-set deletion and opened diagonal vs independent full Ptolemy rows:",dict(stats))
```
