```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod
from fractions import Fraction
import numpy as np
import sympy as sp

T=((0,2),(2,4),(4,6),(6,8),(8,10),(0,10),(0,4),(4,8),(0,8))
E=T+((0,1),)
F=((3,5),(7,9),(1,11),(1,5),(5,9),(1,9))
def edge(i,j): return tuple(sorted((i,j)))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
known={edge(i,(i+1)%12):(0,)*10 for i in range(12)}
known.update({e:tuple(int(i==j) for i in range(10)) for j,e in enumerate(E)})
@cache
def p(e):
    if e in known: return {known[e]:1}
    i,j=e
    c,d=next(t for t in T if cross(e,t))
    den=known[c,d]; out=Counter()
    for u,v in ((c,d),(d,c)):
        for a,x in p(edge(i,u)).items():
            for b,y in p(edge(j,v)).items():
                out[tuple(h+k-w for h,k,w in zip(a,b,den))]+=x*y
    return dict(out)

D=sp.zeros(10)
for i,j,k in combinations(range(12),3):
    s=((i,j),(j,k),(i,k))
    if all(t in known for t in s):
        for a,b in zip(s,s[1:]+s[:1]):
            if a in E and b in E:
                x,y=E.index(a),E.index(b)
                D[x,y]+=1; D[y,x]-=1
D=D[:,:9]; rr=list(D.T.rref()[1]); inv=D[rr,:].inv()
assert D*sp.ones(9,1)==sp.Matrix([0]*9+[-1])
def base(P):
    a,b,c,d,e,f=P
    return (0,-a,0,-b,0,-c,-d,-e,-f,c+d+f)
def face(P):
    U=(0,0,0,0,P[5],0,0,0,P[5])
    return tuple(map(int,sp.Matrix(base(P))+D*sp.Matrix(U)))
def tops(P): return P[:3]+(P[4],P[3]+P[5])
def faceval(P,t):
    return prod(comb(n,t) for n in tops(P)) if 0<=t<=min(tops(P)) else 0
def feasible(P,H):
    a=P[:3]; b=P[3:]; e=H[0:6:2]; l=H[1:6:2]; h=H[6:]
    if not all(0<=l[i]<=a[i] and 0<=e[i]<=h[i] for i in range(3)): return False
    u=[min(h[i],l[i]+b[i],b[i]+h[i]-e[i]) for i in range(3)]
    return all(h[i]<=u[i-1]+u[i] for i in range(3))

# Extract the face directly from the individual Ptolemy supports, not from
# the previously used coefficient formula. The first face imposes h_i=e_i.
# On it minimize h_1-h_2 separately in each factor.
HS=[]
for j,f in enumerate(F):
    b=sp.Matrix(base(tuple(int(i==j) for i in range(6))))
    counts=Counter()
    for v,w in p(f).items():
        delta=sp.Matrix(v)-b
        h=inv*delta[rr,:]
        assert D*h==delta and all(i.is_Integer for i in h)
        h=tuple(map(int,h))
        assert all(h[6+i]>=h[2*i] for i in range(3))
        if all(h[6+i]==h[2*i] for i in range(3)): counts[h]+=w
    deficit=min(h[7]-h[8] for h in counts)
    HS.append({h:w for h,w in counts.items() if h[7]-h[8]==deficit})
    print("double-face factor",f,"min",deficit,"heights",
          [tuple(i for i,v in enumerate(h) if v) for h in HS[-1]],flush=True)
    assert deficit==-int(j==5) and len(HS[-1])==2 and set(HS[-1].values())=={1}

S=[p(f) for f in F]
mins=[tuple(map(min,zip(*s))) for s in S]
def pack(v):
    x=0
    for i in v:
        assert 0<=i<=31
        x=32*x+i
    return x
def unpack(x): return tuple((x>>(5*j))&31 for j in reversed(range(10)))
K=[[(pack(tuple(x-y for x,y in zip(a,m))),w) for a,w in s.items()] for s,m in zip(S,mins)]
def expand(P):
    assert all(sum(n*(max(a[i] for a in s)-m[i]) for n,s,m in zip(P,S,mins))<=31 for i in range(10))
    assert prod(sum(s.values())**n for s,n in zip(S,P))<2**63
    k=np.array([0],dtype=np.int64); v=np.ones_like(k)
    for j in sorted(range(6),key=lambda j:-P[j]):
        for _ in range(P[j]):
            kk=np.concatenate([k+t for t,w in K[j]])
            vv=np.concatenate([v*w for t,w in K[j]])
            perm=kk.argsort(kind="stable")
            kk=kk[perm]
            ix=np.r_[0,np.flatnonzero(kk[:-1]!=kk[1:])+1]
            k,v=kk[ix],np.add.reduceat(vv[perm],ix)
    offset=tuple(sum(n*m[i] for n,m in zip(P,mins)) for i in range(10))
    return k,v,offset

for P in ((3,2,2,1,2,1),(2,3,2,1,1,2),(3,3,3,1,1,1)):
    k,v,offset=expand(P)
    hi=k>>5
    starts=np.r_[0,np.flatnonzero(hi[:-1]!=hi[1:])+1,len(k)]
    lens=np.diff(starts)
    assert not np.any((hi[1:]==hi[:-1])&(k[1:]!=k[:-1]+1))
    idx=np.flatnonzero(hi[:-2]==hi[2:])+1
    least=min((Fraction(int(v[i])**2,int(v[i-1])*int(v[i+1])),int(i)) for i in idx)
    assert least[0]>=1
    exp=face(P)
    key=pack(tuple(x-y for x,y in zip(exp[:9],offset[:9]))+(0,))>>5
    l,r=map(int,(hi.searchsorted(key),hi.searchsorted(key,side='right')))
    got={int(i&31)+offset[-1]:int(w) for i,w in zip(k[l:r],v[l:r])}
    expected={exp[-1]-t:faceval(P,t) for t in range(min(tops(P))+1)}
    assert got==expected
    for ri in np.linspace(0,len(lens)-1,101,dtype=int):
        l,r=map(int,starts[ri:ri+2])
        alpha=tuple(a+b for a,b in zip(unpack(int(k[l])),offset))
        delta=sp.Matrix(alpha)-sp.Matrix(base(P))
        h=inv*delta[rr,:]
        assert D*h==delta
        h=tuple(map(int,h))
        predicted=[q for q in range(-1,base(P)[-1]+2) if feasible(P,tuple(x+alpha[-1]-q for x in h))]
        assert predicted==[int(i&31)+offset[-1] for i in k[l:r]]
    print("P",P,"terms",len(k),"rows",len(lens),"interior checks",len(idx),
          "min ratio",least[0],"verified face",exp[:9],sorted(got.items()),flush=True)
    del k,v,hi,starts,idx,lens

for m in (1,1000):
    P=tuple(m*x for x in (2,3,4,5,6,7))
    exp=face(P)
    r=Fraction(faceval(P,m)**2,faceval(P,m-1)*faceval(P,m+1))
    assert r==Fraction(m+1,m)**5*prod(Fraction(j*m+1,j*m) for j in (1,2,3,5,11))
    print("scaled face",m,"old exponents",exp[:9],"q range",(exp[-1]-2*m,exp[-1]),
          "center",exp[-1]-m,"ratio",r,
          "row" if m==1 else "",tuple(faceval(P,t) for t in (2,1,0)) if m==1 else "",flush=True)
```
