```python
from fractions import Fraction as Q
from functools import cache
from math import factorial

@cache
def parts(a):
    if not a:
        return ((),)
    return tuple((j,)+nu for j in range(1,a+1) for nu in parts(a-j)
                 if not nu or nu[0] <= j)

@cache
def down(t):
    return tuple(t[:i]+((x-1,) if x>1 else ())+t[i+1:]
                 for i,x in enumerate(t) if i+1==len(t) or x>t[i+1])

@cache
def f(t):
    return sum(map(f,down(t))) if t else 1

@cache
def edges(t):
    e = []
    for i,x in enumerate(t+(0,)):
        if not i or x<t[i-1]:
            mu = t[:i]+(x+1,)+t[i+1:]
            e.append((x-i,mu,Q(f(mu),(sum(t)+1)*f(t))))
    return tuple(e)

def width(t):
    return t[0] if t else 0

@cache
def F(k,t):
    return f(((k,) if k else ())+t) if width(t)<=k else 0

# Local rate after summing out the up-step: conditional on nu below row k.
# Up-branching at (k,nu) and (k-1,nu) gives this without content products.
@cache
def g(k,t):
    s = k+sum(t)
    return s+1-(width(t)<k)+Q(s*F(k-1,t)-F(k+1,t),F(k,t))

@cache
def U(k,t):
    return sum(p*Q(k-c,k+1-c)**2 for c,mu,p in edges(t))

@cache
def A(k,a):
    return sum(F(k,t)**2 for t in parts(a)) if k>=0 and a>=0 else 0

def L(k,a):
    return Q(A(k,a+1)-A(k-1,a+1),A(k,a))

# On adding a box of content c, the transition measure loses mass ONLY
# at c. Every other old atom x gains a factor (x-c)^2 / ((x-c)^2-1).
# This makes the new measure a mean-preserving spread of the old one.
spreads = 0
for a in range(19):
    for nu in parts(a):
        e = {c:p for c,mu,p in edges(nu)}
        for c,mu,p in edges(nu):
            e1 = {x:q for x,_,q in edges(mu)}
            assert c not in e1 and sum(x*q for x,q in e1.items())==0
            assert all(e1[x] == q*Q((x-c)**2,(x-c)**2-1)
                       for x,q in e.items() if x!=c)
            spreads += 1
print("Transition-measure mean-preserving spreads:",spreads)

# Compare the two laws using a common edge nu -> mu. Under the child law
# mu has weights F(k,mu)^2 and its parent has probabilities f(nu)/f(mu).
# For size use parent (k,nu); for column use (k+1,nu), at the child's size.
# Exact mean gap = mean local gap + signed change of the parent mean.
names = ("size L","column L","normalized TP2 growth")
local = [[0,0,0] for _ in names]
transfer = [[0,0,0] for _ in names]
first = [None]*3
first_transfer_loss = [None]*3
def idx(x):
    return 0 if x>0 else 1 if x==0 else 2

for a in range(19):
    for k in range(1,21):
        Z = A(k,a+1)
        par = [sum(F(l,nu)**2*(g(l,nu) if i<2 else U(l,nu))
                   for nu in parts(a) if width(nu)<=l)/A(l,a)
               for i,l in enumerate((k,k+1,k+1))]
        assert par[0]==L(k,a) and par[1]==L(k+1,a)
        pmean = [0]*3
        locmean = [0]*3
        for mu in parts(a+1):
            if width(mu)>k:
                continue
            gm,um = g(k,mu),U(k,mu)
            for nu in down(mu):
                w = Q(F(k,mu)**2*f(nu),f(mu)*Z)
                values = (g(k,nu),g(k+1,nu),U(k+1,nu))
                z = (gm-values[0],values[1]-gm,values[2]-um)
                assert U(k,nu)>=um   # Discrete concavity of ((k-c)/(k+1-c))^2.
                for i in range(3):
                    local[i][idx(z[i])] += 1
                    if z[i]<0 and first[i] is None:
                        first[i] = (k,a,nu,mu,z[i])
                    pmean[i] += w*values[i]
                    locmean[i] += w*z[i]
        for i in range(3):
            tr = (pmean[i]-par[i])*(1 if i==0 else -1)
            transfer[i][idx(tr)] += 1
            if tr<0 and first_transfer_loss[i] is None:
                first_transfer_loss[i] = (k,a,locmean[i],tr)
            gap = locmean[i]+tr
            if i==0:
                assert gap == L(k,a+1)-L(k,a) >= 0
            elif i==1:
                assert gap == L(k+1,a)-L(k,a+1) > 0
            else:
                s=k+a+1
                raw = Q(A(k+1,a+1),A(k+1,a))-Q(A(k,a+2),A(k,a+1))
                assert raw == Q((s+1)**2,(a+1)*(a+2))*(par[i]+(a+1)*gap) > 0
for i,name in enumerate(names):
    print(name, "local (+,0,-)",local[i],"first local loss",first[i],
          "law-transfer (+,0,-)",transfer[i],
          "first transfer loss (k,a,mean local gap,transfer)",first_transfer_loss[i])
```
