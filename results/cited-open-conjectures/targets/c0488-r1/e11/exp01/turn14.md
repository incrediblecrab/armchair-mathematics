```python
from math import comb
from functools import cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool

@cache
def ci(v,q=0):
    p=[1]
    for k in (2,)*q+(3,)*(v-q):
        p=[sum(p[j-t] for t in range(k) if 0<=j-t<len(p)) for j in range(len(p)+k-1)]
    return tuple(p)

@cache
def grow(x,i):
    if i==0: return 5 if x else 0
    n=x; z=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); z+=comb(k+1,j+1)
    return z-int(i>=2 and x>0)

@cache
def step(P,i,x,y):
    if i>=len(P)-1: return (0<=x<=(P[i] if i<len(P) else 0) and y==0)
    return (0<=x<=P[i] and 0<=y<=P[i+1] and y<=grow(x,i)
            and P[i]-x<=grow(P[i+1]-y,len(P)-2-i))

U,V=ci(5),ci(4)
def reflect(h): return tuple(x-y for x,y in zip(U,h[::-1]))
def caps(h=(1,5,15)):
    i=len(h)
    if i==8:
        if sum(h)==125 and h[7]<=11: yield h+(0,0,0)
        return
    lo=max(7 if i==7 else 0,125-sum(h)-sum(U[i+1:8]))
    for y in range(lo,min(U[i],125-sum(h))+1):
        if step(U,i-1,h[-1],y): yield from caps(h+(y,))

# Rebuild a nested hyperplane-layer test on *all* pure caps:
# layer j = R/((I:l^j)+(l)), with the sum on diagonal i equal to h_i.
# A count match is a diagnostic, not by itself identification of a list.
def layer_solver(link,mixed):
    S=Solver(name="g4"); vp=IDPool()
    one=vp.id(); S.add_clause([one])
    def add(*c):
        if one not in c: S.add_clause(list(set(x for x in c if x!=-one)))
    def unary(n):
        vs=tuple(vp.id() for _ in range(n))
        for a,b in zip(vs,vs[1:]): add(a,-b)
        return vs
    def ge(v,k):
        return one if k<=0 else -one if k>len(v) else v[k-1]
    def neq(v,k): return (-ge(v,k),ge(v,k+1))
    L={(j,i):unary(V[i] if j+i<=7 else 0) for j in range(8) for i in range(9)}
    for j in range(8):
        for i in range(9):
            v=L[j,i]
            if j:
                for k,x in enumerate(v,1): add(-x,ge(L[j-1,i],k))
            if i==8: continue
            w=L[j,i+1]
            for x in range(len(v)+1):
                ys=[y for y in range(len(w)+1)
                    if step(V,i,x,y) or (not link and y<=grow(x,i))]
                add(*neq(v,x),-ge(w,max(ys,default=-1)+1))
            if mixed and i>=2:
                for ed in range(len(L[j,1])+1):
                    for z in range(min(len(L[j,2]),comb(ed+1,2))+1):
                        q=next(q for q in range(ed+1) if z>=comb(ed-q+1,2))
                        P=ci(ed,q)
                        cond=neq(L[j,1],ed)+neq(L[j,2],z)
                        for x in range(len(v)+1):
                            ys=[y for y in range(len(w)+1) if step(P,i,x,y)]
                            add(*cond,*neq(v,x),-ge(w,max(ys,default=-1)+1))
    def plus(v,w):
        t=unary(len(v)+len(w))
        for i in range(len(v)+1):
            for j in range(len(w)+1):
                add(-ge(v,i),-ge(w,j),ge(t,i+j))
                add(ge(v,i+1),ge(w,j+1),-ge(t,i+j+1))
        return t
    sums=[]
    for i in range(8):
        terms=[L[j,i-j] for j in range(i+1)]
        while len(terms)>1:
            terms.sort(key=len)
            a,b,*terms=terms
            terms.append(plus(a,b))
        sums.append(terms[0])
    def check(h):
        ass=[p for v,x in zip(sums,h) for p in (ge(v,x),-ge(v,x+1)) if p!=one]
        return S.solve(assumptions=ass)
    return check,S

A=list(caps())
for link,mixed in [(True,True),(False,False)]:
    start=monotonic()
    check,S=layer_solver(link,mixed)
    B=[a for a in A if check(a)]
    C=[a for a in B if check(reflect(a))]
    print("nested layers, link/mixed",link,mixed,"input/residual/both",len(A),len(B),len(C),
          "both tail counts",sorted(Counter(a[7] for a in C).items()),
          "both a6<=7",sum(a[6]<=7 for a in C),"both a6=8",sum(a[6]==8 for a in C),
          "both a5<15",sum(a[5]<15 for a in C),"seconds",round(monotonic()-start,1),flush=True)
    S.delete()
    if monotonic()-start>110: break
```
