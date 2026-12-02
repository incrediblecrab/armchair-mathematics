```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

# Exhaust every realizable correction multiset at (r,q)=(6,3).
# Independently invert the kernel on the actual maximizing mixed restriction.
q,r,D=3,6,8
lines=([sum(1<<(3*i+j) for j in range(3)) for i in range(3)]
       +[sum(1<<(3*i+(a*i+b)%3) for i in range(3)) for a,b in product(range(3),repeat=2)])
reps={}
for m in range(512):
    k=m.bit_count()
    occ=[(m&l).bit_count() for l in lines]
    e=occ.count(0)
    s=(9-k,e,e+occ.count(1),-int(not k),
       2 if not k else 1 if k==1 else 1-k if max(occ)==k else 0)
    reps.setdefault(s,m)
sigs=list(reps)
kind=["empty" if s[3] else "singleton" if s[4]==1 else
      "collinear" if s[4]<0 else "spanning" for s in sigs]

@cache
def gb(n,k):
    return 1 if k in (0,n) else gb(n-1,k-1)+3**k*gb(n-1,k)
@cache
def H(n):
    if n==0: return (1,)
    h=[3**comb(n,2)]+[0]*(n-1)
    for k in range(n-1):
        a=gb(n,k)*3**comb(n-k,2)
        for i,b in enumerate(H(k)):
            for j in range(1,n-k): h[i+j]+=a*b
    return tuple(h)
def G(n):
    g=[]
    for i in range((n-1)//2+1):
        g.append(H(n)[i]-sum(a*comb(n-1-2*j,i-j) for j,a in enumerate(g)))
    return tuple(g+[0]*(3-len(g)))

P,X,Y,Z=map(G,(6,5,4,3))
tY=(0,*Y[:2]); tZ=(0,*Z[:2])
base=tuple(p-4*x+y-ty for p,x,y,ty in zip(P,X,Y,tY))
delta=[tuple(-m*x+e*y-b*ty+c*z+d*tz for x,y,ty,z,tz in zip(X,Y,tY,Z,tZ))
       for m,e,b,c,d in sigs]
stats={}; distinct=set()
for v in combinations_with_replacement(range(len(sigs)),D):
    a,b,c=(base[i]+sum(delta[j][i] for j in v) for i in range(3))
    disc=b*b-4*a*c
    assert min(a,b,c,disc)>0
    distinct.add((a,b,c))
    mix=any(kind[j]=="collinear" for j in v) and any(kind[j]=="spanning" for j in v)
    for key in (("all","mixed") if mix else ("all",)):
        if key not in stats: stats[key]=[0,0,1,None,None,None]
        S=stats[key]; S[0]+=1
        if 4*a*c*S[2]>S[1]*b*b:
            S[1:4]=[4*a*c,b*b,(v,(a,b,c))]
        if S[4] is None or disc<S[4]: S[4:]=[disc,(v,(a,b,c))]
print("distinct exact gamma polynomials",len(distinct))
for tag,(n,num,den,hi,d,lo) in stats.items():
    print(tag,"multisets",n,"max R",Fraction(num,den),"min discriminant",d)
    for label,(v,g) in (("max R",hi),("min disc",lo)):
        print(label,"affine masks",[reps[sigs[j]] for j in v],"gamma",g)

v,g=stats["mixed"][3]
masks=[reps[sigs[j]] for j in v]
pat=dict(zip(product((1,2),repeat=3),masks,strict=True))
pts=[p for p in product(range(3),repeat=6) if next((a for a in p if a),0)==1]
def keep(p):
    u=p[:4]
    if not any(u): return False
    if 0 in u: return True
    return bool(pat[u[1:]]>>(3*p[4]+p[5])&1)
ground=sum(1<<j for j,p in enumerate(pts) if keep(p))
hyp=[sum(1<<j for j,p in enumerate(pts) if sum(a*b for a,b in zip(u,p))%3==0)
     for u in pts]
levels={r:[(1<<len(pts))-1]}
covers={}; active={0:np.array([True])}
for k in range(r,0,-1):
    ids={}; child=[]; parent=[]; live=[]
    for i,f in enumerate(levels[k]):
        fs={f&h for h in hyp}
        fs.discard(f)
        assert len(fs)==(3**k-1)//2
        a=f&ground
        live.append(all(a&s!=a for s in fs))
        for s in fs:
            child.append(ids.setdefault(s,len(ids)))
            parent.append(i)
    active[k]=np.array(live)
    levels[k-1]=list(ids)
    covers[k]=csr_matrix((np.ones(len(child),dtype=np.int64),(child,parent)),
                         shape=(len(ids),len(levels[k])))
print("spanned ambient flats",tuple(int(active[k].sum()) for k in range(r+1)),flush=True)

# Exact top-column inversion. With U=(H*)^sgn, the defining equation is
# overline(chi^rev) U=-delta. On multiplying by zeta^rev one obtains
# A U=zeta^rev, A_st=1+x+...+x^rho_st. Deleted flats get zero as
# sources, but the complete ambient cover graph transports rank sums.
# Divide by [n-k]_3 because that many covers lie between a fixed rank-k
# subspace and a fixed rank-n superspace at the first upward step.
xx=np.arange(7,dtype=np.int64)
lim=(1<<63)-1
def absmax(a): return max(abs(int(a.min())),abs(int(a.max())))
vals={r:np.ones((1,len(xx)),dtype=np.int64)}
for k in range(r-1,-1,-1):
    cur=np.tile(xx**(r-k),(len(levels[k]),1))
    rowmax=int(covers[k+1].getnnz(axis=1).max())
    for n in range(k+1,r+1):
        old=vals[n]
        assert rowmax*absmax(old)<lim
        total=covers[k+1]@old
        divisor=(3**(n-k)-1)//2
        assert np.all(total%divisor==0)
        vals[n]=total//divisor
        weight=sum(xx**j for j in range(n-k+1))
        assert absmax(cur)+int(max(weight))*absmax(vals[n])<lim
        cur-=weight*vals[n]
    cur[~active[k]]=0
    vals[k]=cur
x=sp.Symbol("x")
evaluations=list(map(int,vals[0][0]))
h=sp.Poly(sp.interpolate(list(enumerate(evaluations)),x),x,domain=sp.ZZ)
expected=sum(a*x**i*(1+x)**(r-1-2*i) for i,a in enumerate(g))
assert h==sp.Poly(expected,x,domain=sp.ZZ)
a,b,c=g
print("independent inversion for maximizer among collinear/spanning mixtures:",
      "H*(0..6)",evaluations,"H* constant first",h.all_coeffs()[::-1],
      "gamma discriminant",b*b-4*a*c)
```
