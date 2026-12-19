```python
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from itertools import product, pairwise
from math import comb, lcm
from scipy.optimize import linprog
import time

seed=((0,2),(0,3),(0,4),(0,5),(0,7),(5,7))
arcs=((1,8),(2,8),(3,6),(3,8),(4,6),(6,8))
base=(2,2,4,3,5,1)
u=(0,3,-2,-4,-3,-5)
words=(("","5","45","345","2345","12345"),("","5","45","345","2345"),
       ("","4","34","46","346"),("","5","45","345"),("","4","46"),("","6","56"))
S=[[tuple(int(str(j) in w) for j in range(1,7)) for w in W] for W in words]
pref=((0,0,0,0,-1,0),(1,0,0,0,-1,0),(0,1,0,-1,0,0),
      (0,1,0,0,-1,0),(0,0,1,-1,0,0),(0,0,0,0,0,-1))
def laurent(i,h):
    a,b,c,d,e,f=h
    return tuple(x+y for x,y in zip(pref[i],(-b,a-c,b-d,c-e+f,d-f,e-d)))
def ht(v):
    a,b,c,d,e,f=v
    return (b+d+e+f,-a,d+e+f,-a-c,f-a-c,-a-c-e)
zero=(0,)*6
units=[tuple(int(i==j) for i in range(6)) for j in range(6)]
@cache
def P(i,j):
    if i>j: return P(j,i)
    if j==i+1 or (i,j)==(0,8): return Counter({zero:1})
    if (i,j) in seed: return Counter({units[seed.index((i,j))]:1})
    h=next(h for h,(k,l) in enumerate(seed) if i<k<j<l or k<i<l<j)
    k,l=seed[h]
    ans=Counter()
    for A,B in ((P(i,k),P(j,l)),(P(i,l),P(j,k))):
        for v,c in A.items():
            for w,d in B.items():
                ans[tuple(x+y-t for x,y,t in zip(v,w,units[h]))]+=c*d
    return ans
for i,arc in enumerate(arcs):
    assert P(*arc)==Counter(laurent(i,v) for v in S[i])
z=ht(tuple(x-sum(p*f[k] for p,f in zip(base,pref)) for k,x in enumerate(u)))
step=ht(units[4])
assert (z,step)==((1,2,5,9,5,5),(1,0,1,0,0,-1))

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def rat(x): return Fraction(float(x)).limit_denominator(10000)
def iw(w):
    w=list(map(rat,w))
    q=lcm(*(x.denominator for x in w))
    return tuple(int(q*x) for x in w),q
loss=[[[(tuple(x-y for x,y in zip(v,t))) for t in V if t!=v] for v in V] for V in S]
def vertices():
    todo=[((),[])]
    for i in range(6):
        nxt=[]
        for prefix,ds in todo:
            for j,extra in enumerate(loss[i]):
                d=ds+extra
                opt=linprog([0]*6,A_ub=[[-x for x in t] for t in d],
                            b_ub=[-1]*len(d),bounds=(None,None))
                if opt.success:
                    w,q=iw(opt.x)
                    assert all(dot(w,t)>=q for t in d)
                    nxt.append((prefix+(j,),d))
                else:
                    A=list(zip(*d))+[(1,)*len(d)]
                    f=linprog([0]*len(d),A_eq=A,b_eq=[0]*6+[1])
                    assert f.success
                    v=list(map(rat,f.x))
                    assert min(v)>=0 and [dot(t,v) for t in A]==[0]*6+[1]
        todo=nxt
    return [v for v,_ in todo]

@lru_cache(120000)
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

@cache
def lpdata(v):
    d=[(i,t) for i,j in enumerate(v) for t in loss[i][j]]
    V=tuple(sum(base[i]*S[i][v[i]][k] for i in range(6))-z[k] for k in range(6))
    A=[[-x for x in t]+[0] for i,t in d]+[[x+s*y for x,y in zip(V,step)]+[-1] for s in (-1,1)]
    return d,V,A
def degree(v,p):
    d,V,A=lpdata(v)
    opt=linprog([0]*6+[1],A_ub=A,b_ub=[-p[i] for i,t in d]+[0,0],bounds=(None,None))
    assert opt.success
    w,q=iw(opt.x[:6])
    assert all(dot(w,t)>=q*p[i] for i,t in d)
    return (dot(w,V)+abs(dot(w,step)))//q

def diff(vals):
    out=[]
    while vals:
        out.append(vals[0])
        vals=[b-a for a,b in pairwise(vals)]
    while len(out)>1 and out[-1]==0: out.pop()
    return out
def certify(v,p):
    cap=degree(v,p)
    v1,v2=[tuple(sum(S[i][v[i]][k] for i in range(6) if p[i]==r)
                 for k in range(6)) for r in (1,2)]
    def at(n):
        return row(tuple(m+(n**t if t else 0) for m,t in zip(base,p)),
                   tuple(t+n*a+n*n*b for t,a,b in zip(z,v1,v2)))
    vals=[at(n) for n in range(cap+1)]
    coeff=[diff(list(c)) for c in zip(*vals)]
    assert all(min(c)>=0 for c in coeff)
    deg=max(map(len,coeff))-1
    def extrap(n):
        return tuple(sum(B(n,i)*v for i,v in enumerate(c)) for c in coeff)
    assert extrap(cap+1)==at(cap+1)
    vals=(vals+[extrap(n) for n in range(cap+1,2*deg+1)])[:2*deg+1]
    U=diff([m*m for l,m,r in vals])
    V=diff([l*r for l,m,r in vals])
    size=max(len(U),len(V))
    U += [0]*(size-len(U)); V += [0]*(size-len(V))
    assert min(U)>=0 and min(V)>=0 and V[0]>0
    idx=0
    for i in range(1,size):
        if V[i] and U[i]*V[idx]<U[idx]*V[i]: idx=i
    return (Fraction(U[idx],V[idx]),idx,size-1,
            sum(a!=b for a,b in zip(U,V)),(U[-1],V[-1]),coeff)

verts=vertices()
assert len(verts)==100
sharp=(4,4,2,3,1,2)
r,idx,d,nz,uv,cs=certify(sharp,(1,)*6)
vs=[laurent(i,S[i][j]) for i,j in enumerate(sharp)]
print("sharp all-linear ray: words, Laurent center drift, component degrees, top Newton coefficients:",
      [words[i][j] for i,j in enumerate(sharp)],tuple(map(sum,zip(*vs))),
      [len(c)-1 for c in cs],[c[-1] for c in cs])
print("top M^2,LR Newton coefficients, ratio, degree and minimizing index:",uv,Fraction(*uv),d,idx,flush=True)

# Projection is exhaustive: a small generic perturbation of a strict
# exposing weight on the active factors breaks ties on all inactive factors.
start=time.monotonic()
count=nzsum=maxdeg=patterns=0
worst=None
for k in range(7):
    ncases=ns=0
    low=None
    for p in (p for p in product((0,1,2),repeat=6) if sum(bool(t) for t in p)==k):
        active=[i for i,t in enumerate(p) if t]
        representatives={}
        for v in verts:
            representatives.setdefault(tuple(v[i] for i in active),v)
        for key,v in representatives.items():
            r,idx,dd,nn,_,_=certify(v,p)
            entry=(r,p,key,idx)
            if low is None or entry<low: low=entry
            if worst is None or entry<worst: worst=entry
            assert r>=1,entry
            maxdeg=max(maxdeg,dd); nzsum+=nn; ncases+=1
        ns+=1
    patterns+=ns; count+=ncases
    print("active factors, assignments, distinct assignment/vertex cases, weakest bound, seconds:",
          k,ns,ncases,low,round(time.monotonic()-start,1),flush=True)
print("exhaustive totals: assignments, cases, nonzero determinant differences, max degree, worst:",
      patterns,count,nzsum,maxdeg,worst)
```
