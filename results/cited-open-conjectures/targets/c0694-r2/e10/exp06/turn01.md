```python
from collections import Counter
from functools import lru_cache
from itertools import product, permutations
from math import factorial, prod, comb
from fractions import Fraction

@lru_cache(None)
def parts(n, m=16):
    if n == 0:
        return ((),)
    return tuple((i,)+q for i in range(min(m,n),0,-1) for q in parts(n-i,i))

@lru_cache(None)
def chi(lam, cyc):
    if not cyc:
        return int(not lam)
    r = len(lam)
    beta = [a+r-i-1 for i,a in enumerate(lam)]
    k = cyc[0]
    s = 0
    for b in beta:
        c = b-k
        if c<0 or c in beta:
            continue
        v = sorted([d for d in beta if d!=b]+[c],reverse=True)
        nu = tuple(x for i,d in enumerate(v) if (x:=d-r+i+1)>0)
        s += (-1)**sum(c<d<b for d in beta)*chi(nu,cyc[1:])
    return s

def ty(p):
    seen=set()
    a=[]
    for i in range(len(p)):
        if i not in seen:
            j=i; k=0
            while j not in seen:
                seen.add(j); k+=1; j=p[j]
            a.append(k)
    return tuple(sorted(a,reverse=True))

def sym(n):
    return Counter({p:factorial(n)//prod(k**v*factorial(v) for k,v in Counter(p).items()) for p in parts(n)})
def join(p,q):
    return tuple(sorted(p+q,reverse=True))
def dp(a,b):
    c=Counter()
    for p,x in a.items():
        for q,y in b.items():
            c[join(p,q)]+=x*y
    return c
def wreath2(a):
    b=dp(a,a)
    for p,x in a.items(): b[tuple(2*i for i in p)]+=sum(a.values())*x
    return b
def mul(x,y):
    z=0
    while y:
        if y&1: z^=x
        x=(x<<1) ^ (11 if x&4 else 0); y>>=1
    return z
def pw(x,k):
    z=1
    for _ in range(k): z=mul(z,x)
    return z
def mob(a,b,c,d,e):
    p=[]
    for x in range(9):
        n,h=(a,c) if x==8 else (mul(a,pw(x,e))^b,mul(c,pw(x,e))^d)
        p.append(mul(n,pw(h,6)) if h else 8)
    return tuple(p)
L={mob(a,b,c,d,e) for a,b,c,d in product(range(8),repeat=4)
   if mul(a,d)!=mul(b,c) for e in (1,2,4)}
A={tuple(mul(u,x)^v for x in range(8)) for u in range(1,8) for v in range(8)}
K={tuple(p[i%8]+8*((i//8)^w) for i in range(16)) for p in A for w in range(2)}
assert len(L)==1512 and len(K)==112
def profile(P): return Counter(map(ty,P))
lc,ac,kc=map(profile,(L,A,K))
print("L and K support histograms",
      [dict(sorted(Counter(sum(i!=j for i,j in enumerate(p)) for p in P).items())) for P in (L,K)])
def even(c):
    return Counter({p:x for p,x in c.items() if (sum(p)-len(p))%2==0})
def fixed(c,n):
    return dp(c,Counter({(1,)*n:1}))
def inv(c,lam):
    a=sum(x*chi(lam,p) for p,x in c.items())
    t,r=divmod(a,sum(c.values())); assert not r
    return t

Z=[p for p in parts(16) if sum(a*(a-1)//2-i*a for i,a in enumerate(p))==0]
print("zero content",list(enumerate(Z)))
H={}
for n in range(1,8):
    H[f'L*S{n}']=dp(lc,fixed(sym(n),7-n))
H['L*AGL1(7)']=dp(lc,profile({tuple((u*x+v)%7 for x in range(7)) for u in range(1,7) for v in range(7)}))
def aff3():
    return {tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^v for x in range(8))
            for a,b,c in permutations(range(1,8),3) if c!=a^b for v in range(8)}
B=aff3()
def flips(c,code):
    # c acts on the eight vertical pairs; enumerate its cycle index with sign flips.
    ans=Counter()
    for p,w in c.items():
        rep=[]; o=0
        for k in p:
            rep.append(((1<<k)-1)<<o); o+=k
        for z in code:
            t=[]
            for k,mask in zip(p,rep):
                t+= [2*k] if (z&mask).bit_count()%2 else [k,k]
            ans[tuple(sorted(t,reverse=True))]+=w
    return ans
def actual_flips(P,code):
    ans=Counter()
    for p in P:
        masks=[];seen=set()
        for x in range(8):
            if x not in seen:
                m=0
                while x not in seen: seen.add(x);m|=1<<x;x=p[x]
                masks.append(m)
        for z in code:
            t=[]
            for m in masks:
                k=m.bit_count()
                t+=[2*k] if (m&z).bit_count()%2 else [k,k]
            ans[tuple(sorted(t,reverse=True))]+=1
    return ans
J={'K':kc}
rm={sum((((a&x).bit_count()+b)%2)<<x for x in range(8)) for a in range(8) for b in range(2)}
for name,P,c in [('AGL1',A,ac),('AGL3',B,profile(B)),('A8',None,even(sym(8))),('S8',None,sym(8))]:
    J['layers '+name]=wreath2(c)
    for cname,code in [('constant',[0,255]),('even',[z for z in range(256) if z.bit_count()%2==0]),('all',range(256))]:
        J[name+' '+cname]=flips(c,code)
    if P is not None: J[name+' affine']=actual_flips(P,rm)
assert J['AGL1 constant']==kc
hv={k:[inv(v,p) for p in Z] for k,v in H.items()}
jv={k:[inv(v,p) for p in Z] for k,v in J.items()}
for k,v in hv.items(): print(k,v)
for k,v in jv.items():
    print(k,'order/K',sum(J[k].values())//112,'nonzero kernel indices',[i for i,x in enumerate(v) if x])
print("uniform pairs and numerator per unit stabilizer; divide by intersection order")
for h,u in hv.items():
    for j,v in jv.items():
        if not any(x*y for x,y in zip(u,v)):
            print(h,j,Fraction(sum(H[h].values())*sum(J[j].values()),240*1512*112))
print("placement orbits, even columns, required columns",
      factorial(16)//(factorial(9)*112),factorial(16)//(2*1512*112),factorial(14)//(1512*112))
```
