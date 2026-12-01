```python
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction

@cache
def Q(n,k,q):
    if k < 0 or k > n: return 0
    if k == 0: return 1
    return Q(n-1,k-1,q) + q**k * Q(n-1,k,q)

# Only coefficients through x^2 are needed. Each summand is
# w * (1+x+...+x^(m-1)) * f, computed modulo x^3.
def collect(terms):
    A=B=C=0
    for w,m,(a,b,c) in terms:
        A += w*a
        B += w*(b+(a if m>=2 else 0))
        C += w*(c+(b if m>=2 else 0)+(a if m>=3 else 0))
    return A,B,C

def gamma(f):
    a,b,c=f
    B=b-5*a
    return a,B,c-10*a-3*B

@cache
def F(i,j,q):
    # Bottom row of the inverse of B_uv=(-1)^d [d+1]_x.
    if i+j==0: return 1,0,0
    return collect(((-1)**(d+1)*Q(i,h,q)*comb(j,k),d+1,F(h,k,q))
                   for h in range(i+1) for k in range(j+1)
                   if (d:=i+j-h-k)>0)

@cache
def columns(q):
    # H*=F Z(-x). Eliminating F_{0,top} gives a weight
    # (-1)^(d+1) [d]_x for every proper flat of corank d.
    return tuple(gamma(collect(((-1)**(d+1)*Q(6,i,q),d,F(i,j,q))
                               for i in range(6-j) for d in [6-i-j]))
                 for j in range(6))

def base(q,n):
    ns=[comb(n,j) for j in range(6)]
    return tuple(sum(a*b for a,b in zip(ns,row)) for row in zip(*columns(q)))

@cache
def delta(s):
    block=collect(((-1)**(6-k)*comb(s,k),6-k,F(0,k,2)) for k in range(5))
    return gamma(tuple(x-comb(s,5)*y for x,y in zip(block,F(0,5,2))))

def add(g,h,b):
    return tuple(x+b*y for x,y in zip(g,h))

def polar(g,h):
    a,b,c=g; u,v,w=h
    return b*v-2*(a*w+c*u)

def minimum(q,p,s):
    g=base(q,p*s); h=delta(s); L=p**5
    k=polar(h,h); v=-polar(g,h)
    bs={0,L}
    if k>0 and 0<v<k*L:
        bs.update((v//k,(v+k-1)//k))
    return min((polar(f,f),b,f) for b in bs for f in [add(g,h,b)])

assert delta(6)==(-1,-52,-136)
print("G0, delta, (Dmin,b,Gmin) at (2,7,6):",
      base(2,42),delta(6),minimum(2,7,6),flush=True)

best=near=None
counts=[0,0,0]
qs=(2,3,4,5,7,8,9,11,16,25,49,101,256,1009,65537)
ps=(7,11,13,17,19,23,29,31,43,61,97,127,257,1009,65537)
for q,p in product(qs,ps):
    ss=range(6,p+1) if p<=127 else sorted({6,7,11,p//8,p//4,p//2,p-1,p})
    for s in ss:
        d,b,g=minimum(q,p,s)
        counts[0 if b==0 else 1 if b==p**5 else 2]+=1
        key=(d,q,p,s,b,g)
        if best is None or key<best: best=key
        ratio=Fraction(d,g[1]**2)
        if near is None or ratio<near[0]: near=(ratio,key)
print("left/right/interior minima:",counts,"least D:",best,
      "least D/B^2 at minimizing b:",near,flush=True)

# Universal sign test: D(lambda*p^5) has quadratic Bernstein
# coefficients polar(L,L), polar(L,R), polar(R,R). In q-2,p-s,s-6
# their degree bounds are (30,10,20): each projective flag has
# degree <=15 and each proper flat uses at most five paving ranks.
dims=(31,11,21)
T={}
for i,j,k in product(*(range(n) for n in dims)):
    q=2+i; s=6+k; p=s+j
    L=base(q,p*s); R=add(L,delta(s),p**5)
    T[i,j,k]=polar(L,L),polar(L,R),polar(R,R)
for axis,n in enumerate(dims):
    for idx in product(*(range(1 if h==axis else m) for h,m in enumerate(dims))):
        keys=[idx[:axis]+(z,)+idx[axis+1:] for z in range(n)]
        line=[T[key] for key in keys]
        for key in keys:
            T[key]=line[0]
            line=[(b[0]-a[0],b[1]-a[1],b[2]-a[2]) for a,b in zip(line,line[1:])]
for h,name in enumerate(("D0","mixed","Dmax")):
    neg=[(idx,v[h]) for idx,v in T.items() if v[h]<0]
    print(name,"constant",T[0,0,0][h],"positive",sum(v[h]>0 for v in T.values()),
          "negative",len(neg),"first negative",neg[:1])
```
