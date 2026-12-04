```python
from itertools import product, pairwise
from functools import lru_cache
from fractions import Fraction
from math import comb,lcm
from collections import Counter
import time
from scipy.optimize import linprog

words=(("","5","45","345","2345","12345"),("","5","45","345","2345"),
       ("","4","34","46","346"),("","5","45","345"),("","4","46"),("","6","56"))
S=[[tuple(int(str(j) in w) for j in range(1,7)) for w in W] for W in words]
base=(2,2,4,3,5,1)
z=(1,2,5,9,5,5)
step=(1,0,1,0,0,-1)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def rat(x): return Fraction(float(x)).limit_denominator(10000)
def iw(w):
    w=list(map(rat,w))
    q=lcm(*(x.denominator for x in w))
    return tuple(int(q*x) for x in w),q
loss=[[[(tuple(x-y for x,y in zip(v,t))) for t in V if t!=v] for v in V] for V in S]
def vertices():
    # Extend only strictly exposed prefixes. Check infeasibility over Q as well.
    todo=[((),[])]
    for i in range(6):
        nxt=[]
        for prefix,ds in todo:
            for j,extra in enumerate(loss[i]):
                d=ds+extra
                neg=[[-x for x in t] for t in d]
                opt=linprog([0]*6,A_ub=neg,b_ub=[-1]*len(d),bounds=(None,None))
                if opt.success:
                    w,q=iw(opt.x)
                    assert all(dot(w,t)>=q for t in d)
                    nxt.append((prefix+(j,),d))
                else:
                    A=list(zip(*d))+[(1,)*len(d)]
                    b=[0]*6+[1]
                    f=linprog([0]*len(d),A_eq=A,b_eq=b)
                    assert f.success
                    v=list(map(rat,f.x))
                    assert min(v)>=0 and [dot(t,v) for t in A]==b
        todo=nxt
    return [v for v,_ in todo]

@lru_cache(150000)
def B(n,k): return comb(n,k) if 0<=k<=n else 0
def row(p,h):
    A,Bb,C,D,E,F=p
    h1,h2,h3,h4,h5,h6=h
    I,H,T=h4-h2,h5-h2,A+Bb+D-h2
    v0=max(0,H-T)
    ans=[]
    for s in (-1,0,1):
        x,y=h3+s-h2,h6-s
        total=0
        for k in range(max(0,I-H+v0,y-F),min(I,C+E,C+I-x)+1):
            c3=sum(B(C,k-i)*B(E,i)*B(I-i,x)
                   for i in range(max(0,k-C),min(E,k,I-x)+1))
            c6=sum(B(F,v)*B(T,H-v)*B(H-v,I-k)*B(k+F-v,y-v)
                   for v in range(v0,min(F,H-I+k,y)+1))
            total+=c3*c6
        ans.append(B(A,h1+s)*B(A+Bb-h1-s,h2-h1-s)*total)
    return tuple(ans)
assert row(base,z)==(1444800,3066600,359000)

def diff(vals):
    out=[]
    while vals:
        out.append(vals[0])
        vals=[b-a for a,b in pairwise(vals)]
    while len(out)>1 and out[-1]==0: out.pop()
    return out

# With all six factors amplified, the same maximizing words also give
# max(lambda.supp F0), so no auxiliary LP variables except the height bound.
def degcap(vs,pows):
    d=[(t,p) for i,(j,p) in enumerate(zip(vs,pows)) for t in loss[i][j]]
    V=[sum(base[i]*S[i][vs[i]][k] for i in range(6))-z[k] for k in range(6)]
    A=[[-x for x in t]+[0] for t,p in d]+[[x+s*y for x,y in zip(V,step)]+[-1] for s in (-1,1)]
    f=linprog([0]*6+[1],A_ub=A,b_ub=[-p for t,p in d]+[0,0],bounds=(None,None))
    assert f.success
    w,q=iw(f.x[:6])
    assert all(dot(w,t)>=q*p for t,p in d)
    return (dot(w,V)+abs(dot(w,step)))//q

def test(vs,pows):
    cap=degcap(vs,pows)
    v1,v2=[tuple(sum(S[i][vs[i]][k] for i in range(6) if pows[i]==p)
                 for k in range(6)) for p in (1,2)]
    def at(n):
        return row(tuple(m+n**p for m,p in zip(base,pows)),
                   tuple(t+n*a+n*n*b for t,a,b in zip(z,v1,v2)))
    vals=[at(n) for n in range(cap+1)]
    coeff=list(map(lambda x:diff(list(x)),zip(*vals)))
    deg=max(map(len,coeff))-1
    assert min(min(c) for c in coeff)>=0
    def extrap(n):
        return tuple(sum(B(n,i)*v for i,v in enumerate(c)) for c in coeff)
    assert extrap(cap+1)==at(cap+1)
    vals+= [extrap(n) for n in range(cap+1,2*deg+1)]
    vals=vals[:2*deg+1]
    U=diff([m*m for l,m,r in vals])
    V=diff([l*r for l,m,r in vals])
    size=max(len(U),len(V))
    U+= [0]*(size-len(U)); V+=[0]*(size-len(V))
    assert min(U)>=0 and min(V)>=0
    idx=min((i for i in range(size) if V[i]),key=lambda i:Fraction(U[i],V[i]))
    lower=Fraction(U[idx],V[idx])
    if lower<1:
        print("WEAK",vs,pows,lower,[(n,v) for n,v in enumerate(vals) if v[1]**2<v[0]*v[2]][:1],flush=True)
    return lower,idx,sum(a!=b for a,b in zip(U,V)),len(diff([m*m-l*r for l,m,r in vals]))-1

verts=vertices()
print("full common vertices",len(verts),flush=True)
start=time.monotonic()
patterns=sorted(product((1,2),repeat=6),key=lambda p:(p.count(2),p))
total=nz=0
worst=None
degmax=0
for j,p in enumerate(patterns):
    low=None
    for v in verts:
        r,idx,nn,dd=test(v,p)
        total+=1; nz+=nn; degmax=max(degmax,dd)
        entry=(r,idx,v,p)
        if low is None or entry<low: low=entry
        if worst is None or entry<worst: worst=entry
    print("pattern",j,p,"minimum certified ratio / Newton index / words",low[:3],
          "cumulative seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>267:
        break
print("full-support ray counts, nonzero determinant differences, largest degree, weakest bound:",
      total,nz,degmax,worst,flush=True)
```
