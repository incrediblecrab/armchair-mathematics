```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb, factorial
import numpy as np
import sympy as sp

# Vary one copy multiplicity without a cutoff, and test ALL rows, not
# only the translates of a chosen deficient-fiber center. For a chain
# of ideals the labeled-copy count is exactly a multinomial. The three
# full Laurent coefficients consequently have a common positive factor
# times three bounded-degree polynomials in the bulk cell counts.
T=((0,2),(0,3),(0,5),(3,5))
B=sp.Matrix([[0,-1,0,0],[1,0,-1,1],[0,1,0,-1],[0,-1,1,0]])
I=B.inv()
V=[tuple(map(int,I[:,j])) for j in range(4)]
bd={(0,6)}|{(i,i+1) for i in range(6)}
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
E={x:{tuple(int(i==j) for i in range(4)):1} for j,x in enumerate(T)}
E.update({x:{(0,)*4:1} for x in bd})
def ex(x):
    if x not in E:
        a,c=x;j,(b,d)=next((j,y) for j,y in enumerate(T) if cross(x,y))
        q=lambda i,k:tuple(sorted((i,k)))
        P=Counter()
        for u,v in [(q(a,b),q(c,d)),(q(a,d),q(b,c))]:
            for f,s in ex(u).items():
                for g,t in ex(v).items():
                    P[tuple(f[i]+g[i]-(i==j) for i in range(4))]+=s*t
        E[x]=P
    return E[x]
X=sorted(set(combinations(range(7),2))-bd-set(T))
steps={};gs={};chain={}
for x in X:
    P=ex(x);assert set(P.values())=={1}
    ht=[tuple(map(int,I*sp.Matrix(k))) for k in P]
    lo=tuple(map(min,zip(*ht)));gs[x]=tuple(map(int,B*sp.Matrix(lo)))
    S=sorted([tuple(a-b for a,b in zip(h,lo)) for h in ht],key=sum)
    assert all(z in (0,1) for h in S for z in h)
    steps[x]=S
    if all(all(g>=f for f,g in zip(u,v)) and sum(v)-sum(u)==1 for u,v in zip(S,S[1:])):
        chain[x]=tuple(next(i for i in range(4) if u[i]!=v[i]) for u,v in zip(S,S[1:]))
minimal=[(((1,4),(1,6),(4,6)),range(4)),
         (((1,6),(2,4),(4,6)),range(4)),
         (((2,4),(2,6),(4,6)),(0,))]
families=set()
for k in (3,4):
    for S in combinations(X,k):
        if any(cross(x,y) for x,y in combinations(S,2)):continue
        js={j for F,J in minimal if set(F)<=set(S) for j in J}
        if not js:continue
        for bulk in S:
            if bulk not in chain or len(chain[bulk])>2:continue
            R=tuple(x for x in S if x!=bulk)
            for powers in product(range(1,6),repeat=k-1):
                if sum(powers)>6:continue
                base=tuple(x for x,a in zip(R,powers) for _ in range(a))
                for j in js:families.add((bulk,base,j))
print("A4 unbounded bulk families/directions",len(families),"bulk arcs",
      sorted({b for b,P,j in families}),flush=True)
@cache
def basepoly(xs):
    if not xs:return {(0,)*4:1}
    P=Counter()
    for f,c in basepoly(xs[:-1]).items():
        for g in steps[xs[-1]]:P[tuple(a+b for a,b in zip(f,g))]+=c
    return P
@cache
def falling(d):
    return tuple(factorial(k) for k in range(d+1))
@cache
def pmat(d,inv):
    return np.array([[comb(a,b)*((-1)**(a-b) if inv else 1) if b<=a else 0
                      for b in range(d+1)] for a in range(d+1)],dtype=object)
def transform(A,inv):
    for i,d in enumerate(A.shape):
        C=np.moveaxis(A,i,0)
        A=np.moveaxis((pmat(d-1,inv)@C.reshape(d,-1)).reshape(C.shape),0,i)
    return A

def evalnewton(A,s):
    for z in s:
        row=np.array([comb(z,k) if k<=z else 0 for k in range(A.shape[0])],dtype=object)
        A=np.tensordot(row,A,axes=(0,0))
    return int(A)
def shift1(C,ax):
    D=np.moveaxis(C.copy(),ax,0)
    D[:-1]=D[:-1]+D[1:]
    return np.moveaxis(D,0,ax)
def orthants(C,budget=180):
    # A branch with all nonnegative mixed forward differences at its
    # origin certifies every lattice point on that orthant. The complementary
    # slice fixes one integer coordinate, so this is an exact partition.
    r=C.ndim
    stack=[(C,(0,)*r,tuple(range(r)))];visited=0
    while stack:
        A,org,axes=stack.pop()
        if int(A.flat[0])<0:return "failure",org,visited
        if np.min(A)>=0:continue
        visited+=1
        if visited>budget:return "undecided",None,visited
        nz=np.argwhere(A<0)
        best=None
        for i,k in enumerate(axes):
            if A.shape[i]<=1:continue
            Z=shift1(A,i)
            score=(int(np.count_nonzero(Z<0)),sum(org[t] for t in (k,)),i)
            if best is None or score<best[0]:best=(score,Z,i,k)
        if best is None:raise AssertionError
        _,Z,i,k=best
        new=tuple(a+int(t==k) for t,a in enumerate(org))
        stack.append((Z,new,axes))
        stack.append((np.take(A,0,axis=i),org,axes[:i]+axes[i+1:]))
    return "positive",None,visited

@cache
def certify(data):
    r=len(data[0][0][0])
    D=[max(2*max((p[i] for p,c in data[1]),default=0),
           max(p[i] for p,c in data[0])+max(p[i] for p,c in data[2])) for i in range(r)]
    vals=[]
    for a in data:
        F=np.zeros(tuple(d+1 for d in D),dtype=object)
        for p,c in a:
            for t in p:c*=factorial(t)
            F[p]=c
        vals.append(transform(F,False))
    l,m,r0=vals
    C=transform(m*m-l*r0,True)
    return orthants(C)

stats=Counter();rays=Counter();maxvis=0;worst=None;failed=None;unc=None
for bulk,xs,j in sorted(families):
    P=basepoly(xs);order=chain[bulk];other=tuple(i for i in range(4) if i not in order)
    def bary(z):
        f=[z[i] for i in order]
        return (-f[0],)+tuple(a-b for a,b in zip(f,f[1:]))+(f[-1],)
    slices=[defaultdict(dict) for _ in range(3)]
    v=V[j]
    for g,c in P.items():
        for ix,e in enumerate((-1,0,1)):
            y=tuple(g[i]-e*v[i] for i in other)
            t=bary(tuple(e*w-a for w,a in zip(v,g)))
            assert t not in slices[ix][y]
            slices[ix][y][t]=c
    ray="positive"
    for y in sorted(slices[0].keys()&slices[2].keys()):
        F=[a.get(y,{}) for a in slices]
        # At h+e*v these counts are a_i(m,h)+t_i, where sum(a_i)=m.
        # Put s_i=a_i+M_i. Positive endpoints imply all s_i>=0.
        # Divide every coefficient by m!/prod(s_i!), leaving precisely
        # sum_g P[g] prod_i (s_i)_{M_i-t_i} (falling factorials).
        M=tuple(max(t[i] for a in F for t in a) for i in range(len(order)+1))
        data=tuple(tuple(sorted((tuple(b-a for b,a in zip(M,t)),c) for t,c in f.items())) for f in F)
        typ,s,vis=certify(data)
        stats[typ]+=1
        if vis>maxvis:maxvis=vis;worst=(bulk,xs,j,y)
        if typ=="undecided":
            if ray!="failure":ray=typ
            if unc is None:unc=(bulk,xs,j,y,M)
        if typ=="failure":
            ray=typ
            if failed is None:
                a=tuple(z-b for z,b in zip(s,M));m=sum(a)
                assert m>=0
                h=[0]*4
                for i,z in zip(other,y):h[i]=z
                for t,i in enumerate(order):h[i]=sum(a[t+1:])
                triple=[]
                for f in F:
                    c=0
                    for t,z in f.items():
                        cells=[u+b for u,b in zip(a,t)]
                        if min(cells)<0:continue
                        ways=factorial(m)
                        for cell in cells:ways//=factorial(cell)
                        c+=z*ways
                    triple.append(c)
                l,mid,r=triple;assert mid*mid<l*r
                center=B*sp.Matrix(h)+sum((sp.Matrix(gs[x]) for x in xs),sp.zeros(4,1))+m*sp.Matrix(gs[bulk])
                failed=(T,T[j],xs,bulk,m,tuple(map(int,center)),triple)
                print("COUNTEREXAMPLE",failed,flush=True)
    rays[ray]+=1
print("unbounded monomial-family/directions",dict(rays),"transverse classes",dict(stats),
      "distinct polynomial certificates",certify.cache_info().currsize,
      "largest orthant subdivision count",maxvis,"at",worst,
      "first undecided",unc,"counterexample",failed)
```
