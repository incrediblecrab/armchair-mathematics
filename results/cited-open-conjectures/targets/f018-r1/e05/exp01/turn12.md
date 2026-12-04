```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from fractions import Fraction
import sympy as sp

seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
def edge(i,j): return tuple(sorted((i%9,j%9)))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
wing=[edge(3*i+1,3*i+3) for i in range(3)]
walk={edge(3*i+2-l,3*i+5-r):(i,l,r)
      for i in range(3) for l in (0,1) for r in (0,1)}
D=sorted(set(walk)|set(wing))
V=sp.symbols('a0 a1 a2 x0 x1 x2')
@lru_cache(None)
def diagonal(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return V[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    def P(a,b):return diagonal(edge(a,b))
    return sp.cancel((P(i,k)*P(j,l)+P(i,l)*P(j,k))/P(k,l))

rad=64; unit=[rad**i for i in range(6)]
@lru_cache(None)
def terms(e):
    n,d=sp.fraction(diagonal(e))
    assert d==sp.prod(v for v,f in zip(V,seed) if cross(e,f))
    return tuple((sum(a*b for a,b in zip(u,unit)),int(c)) for u,c in sp.Poly(n,*V).terms())
def direct(s,p):
    assert 2*sum(p)+2<rad
    out={0:1}
    for e,m in zip(s,p):
        for _ in range(m):
            q=defaultdict(int)
            for u,c in out.items():
                for v,b in terms(e):q[u+v]+=b*c
            out=q
    return out
def structure(s,p):
    N=[0]*3; A=[0]*3; B=[0]*3; W=[0]*3
    for e,m in zip(s,p):
        if e in wing:W[wing.index(e)]+=m
        else:
            i,l,r=walk[e];N[i]+=m;A[i]+=m*(1-l);B[i]+=m*r
    K=['F' if A[i]==0 and B[i-1]==N[i-1] else
       'N' if A[i]==N[i] and not B[i-1] else
       'R' if A[i]==N[i] else 'L' for i in range(3)]
    col=[i for i in range(3) if 0<A[i]<N[i] and 0<B[i]<N[i]]
    assert len(col)<=1
    return N,A,B,W,K,col
def rotate(s,k):return tuple(sorted(edge(a+3*k,b+3*k) for a,b in s))

# Recover the opportunity histogram from the Ptolemy row ALONE:
# Q(y) = y^(-base) row(y-1), after removing the endpoint monomial.
# For the opened-path argument, the relevant strengthened assertion is
# log-concavity after dividing Q_u by binom(number of distinguished labels,u).
@lru_cache(maxsize=60000)
def inverse(row):
    return tuple(sum(row[i]*comb(i,k)*(-1)**(i-k) for i in range(k,len(row)))
                 for k in range(len(row)))

counts=Counter(); directions=Counter(); best={}; exceptions={}
for n in range(3,7):
    for s in combinations(D,n):
        if any(cross(e,f) for e,f in combinations(s,2)):continue
        if {walk[e][0] for e in s if e in walk}!={0,1,2}:continue
        orbit={rotate(s,k) for k in range(3)}
        if min(orbit)!=s:continue
        p=tuple(1+(2*i+1)%3 for i in range(n))
        if sum(p)<9:p=(p[0]+9-sum(p),*p[1:])
        N,A,B,W,K,col=structure(s,p)
        js=[j for j in range(3) if K[j] in 'RL' and
            any(K[i]=='L' for i in range(3) if i!=j)]
        if not js:continue
        P=direct(s,p)
        den=tuple(sum(m for e,m in zip(s,p) if cross(e,f)) for f in seed)
        for j in js:
            label=('separable' if not col else 'free right collision'
                   if (col[0]+1)%3==j else 'fixed right deletion')
            directions[label]+=len(orbit)
            cap=A[j] if K[j]=='L' else B[j-1]
            roots={u-u//unit[j]%rad*unit[j] for u in P}
            for root in roots:
                h=tuple(root//w%rad for w in unit[3:])
                E=N[j]+h[j-1]-h[(j+1)%3]
                b=W[j]+(N[j]-A[j]+N[j-1]-h[j] if K[j]=='L' else 0)
                v=root+E*unit[j]
                row=[]
                while (c:=P.get(v,0))>0:
                    row.append(c);v+=unit[j]
                assert row and sum(1 for i in range(E+len(row),2*sum(p)+1)
                                   if root+i*unit[j] in P)==0
                counts[label,'whole Ptolemy rows']+=1
                H=inverse(tuple(row))
                assert min(H)>=0 and all(0<=i-b<=cap for i,c in enumerate(H) if c)
                Q=[H[b+i] if 0<=b+i<len(H) else 0 for i in range(cap+1)]
                nz=[i for i,t in enumerate(Q) if t]
                assert len(nz)==nz[-1]-nz[0]+1
                for i in range(nz[0]+1,nz[-1]):
                    L,M,R=Q[i-1:i+2]
                    lhs=M*M*i*(cap-i);rhs=L*R*(i+1)*(cap-i+1)
                    counts[label,'normalized histogram triples']+=1
                    if label not in best or lhs*best[label][1]<rhs*best[label][0]:
                        best[label]=(lhs,rhs,s,p,j,h,b,i,(L,M,R))
                    if lhs<rhs:
                        counts[label,'ULC obstructions']+=1
                        exceptions.setdefault(label,(s,p,j,h,b,i,Q))
                for i in range(1,len(row)-1):
                    L,M,R=row[i-1:i+2]
                    counts[label,'Laurent triples']+=1
                    if M*M<L*R:
                        v=root+(E+i)*unit[j]
                        ctr=tuple(v//w%rad-d for w,d in zip(unit,den))
                        print("PTOLEMY VIOLATION",seed,s,p,j,ctr,(L,M,R),flush=True)
                        raise SystemExit
print("Central cases beyond right-only/constant, actual orbit sizes:",dict(directions))
print("Exhaustive rows of the selected degree >=9 products:",sorted(counts.items()))
for k,(a,b,*case) in best.items():
    print(k,"minimum normalized histogram ratio",Fraction(a,b),case)
print("Histogram obstructions, if any (not Laurent violations):",exceptions)

s=((1,5),(1,7),(1,8),(2,4),(2,5),(5,7)); p=(1,2,3,1,2,3)
P=direct(s,p)
den=tuple(sum(m for e,m in zip(s,p) if cross(e,f)) for f in seed)
N,*_=structure(s,p)
h=(1,5,3); E=tuple(N[i]+h[i-1]-h[(i+1)%3] for i in range(3))
raw={}
for u,c in P.items():
    a=tuple(u//w%rad for w in unit)
    if a[3:]==h and a[2]==E[2]+2:raw[a[0]-E[0],a[1]-E[1]]=c
X,Y=sp.symbols('X Y')
poly=sum(c*X**i*Y**j for (i,j),c in raw.items())
assert sp.expand(poly-(1+X)**5*(363+45*X+78*Y+10*X*Y))==0
print("Independent Ptolemy reconstruction of the joint-stability obstruction:",
      "support",s,"powers",p,"Laurent base",tuple(a-d for a,d in zip((*E[:2],E[2]+2,*h),den)),
      "bivariate factor",sp.factor(poly))
```
