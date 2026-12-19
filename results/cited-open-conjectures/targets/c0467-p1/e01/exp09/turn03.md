```python
from itertools import permutations
from collections import Counter
from math import factorial, prod, comb
from fractions import Fraction
import sympy as sp

G = [tuple((-1 if m >> i & 1 else 1)*p[i] for i in range(4))
     for p in permutations(range(1,5)) for m in range(16)]
def mul(g,h):
    return tuple((1 if j>0 else -1)*g[abs(j)-1] for j in h)
def typ(g):
    p,n,seen=[],[],set()
    for i in range(4):
        if i in seen: continue
        j,sg,l=i,1,0
        while j not in seen:
            seen.add(j)
            sg*=1 if g[j]>0 else -1
            j=abs(g[j])-1
            l+=1
        (p if sg==1 else n).append(l)
    return tuple(sorted(p)),tuple(sorted(n))
ts=list(dict.fromkeys(map(typ,G)))
size=Counter(map(typ,G))
def powers(g):
    x,H=G[0],[]
    while not H or x!=G[0]:
        H.append(x)
        x=mul(g,x)
    return H
C=[powers(next(g for g in G if typ(g)==t)) for t in ts]
A=sp.Matrix([[384*sum(typ(h)==t for h in H)//(size[t]*len(H))
              for H in C] for t in ts])
diag=[int(A[i,i]) for i in range(20)]
N=sp.diag(*diag)*A.inv()
assert all(x.is_Integer for x in N)
N=[[int(x) for x in row] for row in N.tolist()]
assert all(N[i][i]==1 and 384%diag[i]==0 for i in range(20))
r=[len(p) for p,n in ts]
c=[2**(len(p)+len(n))*prod(p) for p,n in ts]
d=[1+int(any(l%2 for l in p)) for p,n in ts]
def vol(s,a):
    return [factorial(s*j)*(b*a**j)**s//q for j,b,q in zip(r,c,d)]
def invnum(v):
    return [sum(x*y for x,y in zip(row,v)) for row in N]
def cyclic(v):
    return [Fraction(x,z) for x,z in zip(invnum(v),diag)]
v=vol(3,1)
for i,row in enumerate(N):
    neg=[(j,-x) for j,x in enumerate(row) if x<0]
    assert all(r[i]>=r[j] and c[i]>=c[j] for j,_ in neg)
    print("class",i,"r,c,delta",r[i],c[i],d[i],"diag",diag[i],
          "negative terms",neg,"dominance slack at (3,1)",
          v[i]-sum(k*v[j] for j,k in neg))
print("cyclic multiplicities (3,1)",[str(x) for x in cyclic(v)])
for s in range(3,10):
    bad=[]
    for a in range(1,385):
        if any(x%z for x,z in zip(invnum(vol(s,a)),diag)): bad.append(a)
    print("cyclic integrality failures for residues a=1..384 and s=",s,bad[:10])
# For s>=8 the r>0 terms vanish mod 384; r=0 terms have period 2 in s.
assert all(2**(8*len(n))%384==2**(10*len(n))%384 for p,n in ts if not p)

# Determine which low-block Newton differences still need noncyclic stabilizers.
for s in (1,2):
    for step,base in [(1,1),(2,1),(2,2),(4,4),(8,8)]:
        vals=[vol(s,base+step*j) for j in range(4*s+1)]
        print("s,base,step",s,base,step)
        for k in range(4*s+1):
            x=cyclic(vals[0])
            print(k,"negative",[(i,str(z)) for i,z in enumerate(x) if z<0],
                  "nonintegral",[i for i,z in enumerate(x) if z.denominator!=1])
            vals=[[y-x for x,y in zip(v,w)] for v,w in zip(vals,vals[1:])]
```
