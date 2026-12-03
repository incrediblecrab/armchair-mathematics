```python
from math import comb
from functools import cache
from pysat.formula import IDPool
from pysat.solvers import Solver

@cache
def ci(v,q=0):
    p=[1]
    for k in (2,)*q+(3,)*(v-q):
        p=[sum(p[j-t] for t in range(k) if 0<=j-t<len(p)) for j in range(len(p)+k-1)]
    return tuple(p)

@cache
def growth(x,i):
    if i==0: return 5 if x else 0
    z=0; n=x
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); z+=comb(k+1,j+1)
    return z-int(i>=2 and x>0)

def at(P,i): return P[i] if 0<=i<len(P) else 0

@cache
def step(P,i,x,y):
    if not (0<=x<=at(P,i) and 0<=y<=at(P,i+1)): return False
    if i>=len(P)-1: return y==0
    return y<=growth(x,i) and P[i]-x<=growth(P[i+1]-y,len(P)-2-i)

def ht(v,n):
    return next(q for q in range(v+1) if comb(v+1,2)-comb(v-q+1,2)>=n)

U,V=ci(5),ci(4)
g=(1,5,15,15,15,15,5,1)
a=(1,5,15,25,30,26,16,7,0,0,0)
def reflect(h): return tuple(x-at(h,10-i) for i,x in enumerate(U))

# One and the same l for all seven generator additions and for the
# point ideal I. C[j,i] is the section dimension; D is determined.
def common_split(H, use_point=True, force_four=False):
    B=[U]+[reflect(h) for h in H]+([reflect(a)] if use_point else [])
    ip=IDPool(); clauses=[]; X={}; dom={}
    for j,b in enumerate(B):
        for i in range(11):
            vs=([1,4,10][i],) if i<3 else range(max(0,b[i]-b[i-1]),min(b[i],at(V,i))+1)
            dom[j,i]=tuple(vs)
            ids=[X.setdefault((j,i,x),ip.id((j,i,x))) for x in vs]
            clauses.append(ids)
            for k,v in enumerate(ids):
                for w in ids[:k]: clauses.append([-v,-w])
    def ban(*choices):
        clauses.append([-X[t] for t in dict.fromkeys(choices)])
    for j,b in enumerate(B):
        for i in range(2,10):
            for x in dom[j,i]:
                for y in dom[j,i+1]:
                    if not step(V,i,x,y): ban((j,i,x),(j,i+1,y))
        for c3 in dom[j,3]:
            s=15-b[3]+c3
            if (not 0<=s<=15 or (j==7 and force_four and s<4)
                    or (j==0 and s not in (0,1))):
                ban((j,3,c3)); continue
            P=ci(5,ht(5,s))
            for i in range(1,10):
                for x in dom[j,i]:
                    for y in dom[j,i+1]:
                        if not step(P,i-1,b[i]-x,b[i+1]-y):
                            ban((j,3,c3),(j,i,x),(j,i+1,y))
        if j==0:
            # R/((F):l) is Gorenstein, socle degree nine.
            for i in range(1,6):
                k=11-i
                for x in dom[j,i]:
                    for y in dom[j,k]:
                        if b[i]-x!=b[k]-y: ban((j,i,x),(j,k,y))
        if j:
            old=B[j-1]
            for i in range(11):
                for x in dom[j-1,i]:
                    for y in dom[j,i]:
                        if not 0<=x-y<=old[i]-b[i]: ban((j-1,i,x),(j,i,y))
            if j<=7:
                # The image of each added cubic in the old section
                # generates a cyclic ideal (or zero). If its restriction
                # is redundant, it cannot change any section dimension.
                for x in dom[j-1,3]:
                    if x not in dom[j,3]: continue
                    for i in range(4,9):
                        for u in dom[j-1,i]:
                            for v in dom[j,i]:
                                if u!=v: ban((j-1,3,x),(j,3,x),(j-1,i,u),(j,i,v))
    with Solver(bootstrap_with=clauses) as solver:
        if not solver.solve(): return None
        model=set(solver.get_model())
        C=[tuple(next(x for x in dom[j,i] if X[j,i,x] in model) for i in range(11))
           for j in range(len(B))]
        D=[tuple(b[i+1]-c[i+1] for i in range(10)) for b,c in zip(B,C)]
        assert all(all(b[i]==c[i]+(d[i-1] if i else 0) for i in range(11))
                   for b,c,d in zip(B,C,D))
        return C,D

for p4,p5 in [(15,15),(16,17)]:
    for m in (7,8,9,10):
        H=[g]+[(1,5,15,15,p4,p5,m,j) for j in range(2,8)]
        ans=common_split(H)
        print("pencil middle",p4,p5,"terminal shadow",m,
              "joint split through point ideal",bool(ans),flush=True)
        if ans:
            C,D=ans
            print("  s_F,...,s_T,s_I =",tuple(15-d[2] for d in D))
            if m==9:
                for j in (0,1,2,7,8): print(" ",j,"C",C[j],"D",D[j])
        if m==7: assert common_split(H,force_four=True) is None
```
