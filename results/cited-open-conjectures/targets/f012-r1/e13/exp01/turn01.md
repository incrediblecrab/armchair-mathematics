```python
from collections import Counter
from functools import lru_cache
from math import gcd, lcm

L = (1, 2, 3, 4, 6, 12)
F = {1:(1,-1), 2:(1,1), 3:(1,1,1), 4:(1,0,1),
     6:(1,-1,1), 12:(1,0,-1,0,1)}
deg = {i:len(F[i])-1 for i in L}

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)

def types(d, start=0):
    if d == 0:
        yield ()
    for j in range(start,len(L)):
        i = L[j]
        if deg[i] <= d:
            for tail in types(d-deg[i],j):
                yield (i,)+tail

def det(T,o):
    p, fixed = (1,),0
    for i in T:
        j = i//gcd(i,12//o)
        n = deg[i]//deg[j]
        fixed += n*(j==1)
        for _ in range(n):
            p = mul(p,F[j])
    return p,fixed

def lengths(T):
    return tuple(l for l in L if l>1 and
                 lcm(*(i for i in T if l%i==0))==l)

@lru_cache(None)
def orbits(T,cap):
    A = lengths(T)
    need = Counter(T)
    def visit(j,left,S):
        if j==len(A):
            if all(sum(l%i==0 for l in S)>=v for i,v in need.items()):
                yield S
        else:
            l=A[j]
            for n in range(left//l+1):
                yield from visit(j+1,left-n*l,S+(l,)*n)
    return tuple(visit(0,cap,())) if cap>=0 else ()

for d in (9,10):
    allT = list(types(d))
    faithful = [T for T in allT if lcm(*T)==12]
    free = [T for T in faithful if 1 not in T]
    no3 = [T for T in free if 3 not in T]
    print("\ndimension, total, faithful-fixed, faithful-free, free-no3:",
          d,len(allT),len(faithful)-len(free),len(free),len(no3))
    nneg, nscreen, survivors = Counter(), Counter(), []
    for T in free:
        P = {o:det(T,o) for o in L}
        p = P[12][0]
        if 3 not in T:
            q,f = P[4]
            assert f==0 and all((a+2*b)>=0 and (a-b)%3==0 for a,b in zip(q,p))
        for k in range(3,d//2+1):
            v = p[k]
            if v>=0:
                continue
            nneg[k]+=1
            if 3 not in T:
                continue
            nscreen[k]+=1
            h4 = v%3
            cap = d-2*h4-4*v
            S = orbits(T,cap)
            rmin = min(map(sum,orbits(T,sum(T))))
            exact = {o:q[k] for o,(q,f) in P.items() if not f}
            print("T,k,H12,H4lo,Rmin,Rcap,Blo,#multisets,exact-fixed-free-traces:",
                  T,k,v,h4,rmin,cap,rmin-cap,len(S),exact)
            if S:
                survivors.append((T,k,cap,S))
            if d==9:
                print("  generator coefficients ascending:",p)
    print("negative by grade, before/after no-Phi3 screen:",dict(nneg),dict(nscreen))
    for T,k,cap,S in survivors:
        print("survivor",T,k,"counts by ray total",dict(sorted(Counter(map(sum,S)).items())))
        if len(S)<=30:
            print("  multisets",sorted(S,key=lambda s:(sum(s),s)))
    print("six-cycle line: complementary generator determinants and trace in target grades")
    for W in types(d-6):
        if 1 not in W and lcm(6,*W)==12:
            p = mul((1,0,0,0,0,0,1),det(W,12)[0])
            print(W, p[3:d//2+1])
```
