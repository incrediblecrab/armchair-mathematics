```python
from fractions import Fraction
from functools import lru_cache
from collections import Counter
from math import gcd, lcm
import random
import numpy as np
from scipy.optimize import linprog

# Common deletion U is a directed cycle, with its unique dual ray 1_U.
# d -> v, and d has no other successor. Thus G-v has exactly the ray e_d
# whenever the U-ray has positive residual at d. Search for a U-ray that
# strictly tightens the price interval, not merely one with negative residual.
rng = random.Random(671320)
def mat(g, S):
    return tuple(tuple(int(j in g[i]) -
                       int(j != i and j not in g[i] and
                           any(j in g[k] for k in g[i] if k in S))
                       for j in S) for i in S)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def mv(A,x):
    return tuple(dot(r,x) for r in A)

def vm(y,A):
    return tuple(dot(y,c) for c in zip(*A))

def integral(x):
    z = [Fraction(float(t)).limit_denominator(100000) for t in x]
    h = lcm(*(a.denominator for a in z))
    p = tuple(int(a*h) for a in z)
    k = gcd(*p)
    return tuple(t//k for t in p) if k else p

def pos(A):
    # Prove A x > 0 for x>=0, or obtain y>=0, y A<=0 by the alternative.
    n = len(A[0])
    lp = linprog(np.ones(n), A_ub=-np.array(A), b_ub=-np.ones(len(A)),
                 bounds=(0,None),method="highs")
    if lp.success:
        z = integral(lp.x)
        assert min(z)>=0 and min(mv(A,z))>0
        return True,z
    assert lp.status==2
    lp = linprog(np.ones(len(A)),A_ub=np.array(A).T,b_ub=np.zeros(n),
                 A_eq=[np.ones(len(A))],b_eq=[1],bounds=(0,None),method="highs")
    assert lp.success
    y=integral(lp.x)
    assert min(y)>=0 and max(y)>0 and max(vm(y,A))<=0
    return False,y

@lru_cache(maxsize=30000)
def base(m,P,F):
    U=tuple(range(m))
    H=tuple(frozenset({(i+1)%m} | ({m} if i in P else set())) for i in U)+(frozenset(F),)
    A=mat(H,U+(m,))
    forced,z=pos(A[:-1])
    if forced:
        assert z[-1]>0
    return A,forced,z

def private(g,S,a):
    T=tuple(i for i in S if i!=a)
    A,B=mat(g,S),mat(g,T)
    return [(i,j) for k,i in enumerate(T) for l,j in enumerate(T)
            if B[k][l]>A[S.index(i)][S.index(j)]]

stat=Counter()
stored={}
for it in range(36000):
    m=rng.randrange(5,16)
    U=tuple(range(m))
    d,v=m,m+1
    V=U+(d,v)
    # P = predecessors of v on U, F = its successors.
    start=rng.randrange(m)
    P={start,(start+1)%m}
    p=rng.choice([0,.08,.2,.3])
    P.update(i for i in U if rng.random()<p)
    absent=tuple(sorted(set(U)-P))
    if not absent: continue
    f=min(len(absent),rng.choice([1,1,1,2,2,3]))
    F=tuple(sorted(rng.sample(absent,f)))
    oldneg={i for i in U if i not in P and (i+1)%m in P}
    if len(P)<=len(oldneg): continue
    eligible=set(U)-P-oldneg
    D={i for i in eligible if rng.random()<.78}
    D.update(i for i in U if rng.random()<.15)
    a=len(D)-sum(i not in D and (i+1)%m in D for i in U)
    b=len(P)-len(oldneg)-len(D&eligible)
    if a<=0 or b>=0: continue
    stat["common ray has negative price slope"]+=1
    A,forced,z=base(m,tuple(sorted(P)),F)
    if not forced: continue
    stat["mutually forced, negative residual"]+=1
    price=(-b,a)
    # Full-M columns d,v restricted to the rows of G-d, including v itself.
    cd=tuple(int(i in D)-int(i not in D and (i+1)%m in D) for i in U)+(
        -int(bool(set(F)&D)),)
    cv=tuple(int(i in P)-int(i in oldneg or i in D&eligible) for i in U)+(0,)
    assert sum(cd[:-1])==a and sum(cv[:-1])==b
    q=tuple(price[0]*i+price[1]*j for i,j in zip(cd,cv))
    cut,w=pos(tuple(row+(h,) for row,h in zip(A,q)))
    kind="strict tightening" if cut else "redundant common ray"
    stat[kind]+=1
    if kind not in stored:
        g=tuple({(i+1)%m}|({d} if i in D else set())|({v} if i in P else set())
                for i in U)+({v},set(F))
        S=U+(v,)
        T=U+(d,)
        M=mat(g,V)
        assert cd==tuple(M[i][d] for i in S) and cv==tuple(M[i][v] for i in S)
        B=mat(g,T)
        other,z2=pos(B[:-1])
        assert other and z2[-1]>0
        ys=[0]*(m+1);ys[-1]=1
        assert max(vm(ys,B))<=0
        info=dict(out=[sorted(s) for s in g],heads=(d,v),common=(a,b),
                  separators=(z,z2),price=price,
                  private=(private(g,V,d),private(g,S,v),private(g,V,v),private(g,T,d)))
        if cut:
            assert w[-1]>0
            info.update(price_separation_G_minus_d=(w[:-1],w[-1]),
                        strict_margin=mv(tuple(row+(h,) for row,h in zip(A,q)),w),
                        price_separation_G_minus_v="unique dual e_d, residual (0,1)")
        else:
            assert max(vm(w,A))<=0 and dot(q,w)<=0
            info.update(dominating_G_minus_d_ray=w,head_residual=(dot(cd,w),dot(cv,w)))
        stored[kind]=info
    if cut: break
print("trials",it+1,dict(stat),"distinct base LPs cached",base.cache_info())
for k,s in stored.items():
    print(k,s)
```
