```python
from itertools import permutations, product, combinations_with_replacement
from collections import Counter
from math import comb
import sympy as sp

u, t = sp.symbols("u t")
types = [(m,s) for m in range(1,8) for s in range(1+int(m in (3,6,7)))]
def lab(x): return str(x[0])+("s" if x[1] else "")
E = 1+2*u
def direct(T):
    A={(0,1),(1,2),(2,0)}
    for i,(m,s) in enumerate(T):
        c,f=3+2*i,4+2*i
        A.update(permutations((0,c,f),2))
        if m&1: A.add((c,2))
        if m&2: A.add((1,f if s else c))
        if m&4: A.update(((2,c),(c,1)))
    d=2+2*len(T)
    e=[0]+[16**j for j in range(d)]
    V=[0]+[e[b]-e[a] for a,b in A]
    S={0}; L=[1]; g=[]
    for k in range(d//2):
        S={x+y for y in V for x in S}; L.append(len(S))
    for i in range(len(L)):
        h=sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1))
        g.append(h-sum(comb(d-2*j,i-j)*g[j] for j in range(i)))
    return sum(v*u**i for i,v in enumerate(g))

Y={(a,b) for a in range(-2,2) for b in range(-1,a+2)}
outer=[]
for a,b in sorted(Y):
    for F in [[(a,b),(a+1,b),(a+1,b+1)],[(a,b),(a,b+1),(a+1,b+1)]]:
        if set(F)<=Y and (0,0) not in F: outer.append(F)
print("outer triangles",outer)
hexagon=[(c,f) for c,f in product(range(-1,2),repeat=2) if abs(c-f)<=1]
rays=[(1,0),(1,-1),(0,-1),(-1,0),(-1,1),(0,1)]
def fiber(T,y):
    (m,s),(a,b)=T,y
    return [(c,f) for c,f in hexagon if (not m&1 or b-c<=1)
            and (not m&2 or (f if s else c)-a<=1)
            and (not m&4 or max(c-b,a-c)<=1)]

B={}
for x in types:
    vals=[]
    for F in outer:
        weights=list(sp.Matrix([[1,a,b] for a,b in F]).inv()[0,:])
        b0=[sum(w*max(p*c+q*f for c,f in fiber(x,y)) for w,y in zip(weights,F))
            for p,q in rays]
        v=[t**b/(1-t**b) for b in b0]
        num=sp.cancel((1-t)**2*(1+sum(v)+sum(z*v[i-1] for i,z in enumerate(v))))
        assert sp.expand(num).coeff(t,2)==1 and sp.expand(num).coeff(t,0)==1
        g=1+(sp.expand(num).coeff(t,1)-2)*u
        assert sp.expand(num-(1+t)**2*g.subs(u,t/(1+t)**2)).cancel()==0
        vals.append(g)
    B[x]=vals
C0=direct(())+3*u
assert C0==E
one={}; two={}
for x in types:
    one[x]=sp.expand(direct((x,))+u*sum(B[x])-C0*E)
    print("type",lab(x),"outer gammas",B[x],"single correction",one[x])
for x,y in combinations_with_replacement(types,2):
    two[x,y]=sp.expand(direct((x,y))+u*sum(a*b for a,b in zip(B[x],B[y]))
                        -C0*E**2-(one[x]+one[y])*E)
print("pair corrections",Counter(map(str,two.values())))
for x in types:
    print("row",lab(x),[str(two[tuple(sorted((x,y)))]) for y in types])
def formula(T):
    n=len(T)
    out=C0*E**n+sum(one[x] for x in T)*E**(n-1)
    if n>=2:
        out+=sum(two[tuple(sorted((x,y)))] for i,x in enumerate(T) for y in T[:i])*E**(n-2)
    return sp.expand(out-u*sum(sp.prod(B[x][j] for x in T) for j in range(3)))
triples=list(combinations_with_replacement(types,3))
for T in triples:
    assert direct(T)==formula(T),(T,direct(T),formula(T))
print("three-block direct crosschecks",len(triples))
```
