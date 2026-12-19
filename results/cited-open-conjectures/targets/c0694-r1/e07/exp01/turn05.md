```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, prod, lcm
import sympy as sp

n = 16
def partitions(k, top):
    if k == 0:
        yield ()
    for i in range(min(k,top),0,-1):
        for p in partitions(k-i,i):
            yield (i,)+p
parts = list(partitions(n,n))
even = [p for p in parts if (n-len(p))%2==0]
odd = [p for p in parts if (n-len(p))%2]
def full(p):
    return p+(1,)*(n-sum(p))
def size(p):
    return factorial(n)//prod(k**v*factorial(v) for k,v in Counter(p).items())
def transitions(p):
    cycles = []
    a = 0
    for k in p:
        cycles.append(tuple(range(a,a+k)))
        a += k
    idx = {i:j for j,c in enumerate(cycles) for i in c}
    out = Counter()
    for a,b in combinations(range(n),2):
        j,k = idx[a],idx[b]
        if j==k:
            v = list(p)
            t = v.pop(j)
            v.extend((b-a,t-b+a))
        else:
            v = [x for i,x in enumerate(p) if i not in (j,k)]+[p[j]+p[k]]
        out[tuple(sorted(v,reverse=True))] += 1
    assert sum(out.values())==120
    return out
trans = [transitions(p) for p in even]
A = [[c[q] for c in trans] for q in odd]
b = [size(q) for q in odd]
fixed = {():1,(3,):0,(2,2):0,(5,):910,(4,2):6370,(5,3):287784,
         (4,4):134813,(7,):68016,(3,3):2667}
for p,v in fixed.items():
    A.append([int(q==full(p)) for q in even])
    b.append(v)
M = sp.polys.matrices.DomainMatrix.from_Matrix(sp.Matrix([a+[t] for a,t in zip(A,b)]))
R, den, piv = M.rref_den()
print("root class system even types / odd rows / anchored rank / consistent",
      len(even),len(odd),len(piv),len(even) not in piv,flush=True)
if len(even) not in piv:
    mat = R.to_Matrix()
    free = [j for j in range(len(even)) if j not in piv]
    print("free cycle types",[even[j] for j in free],flush=True)
    if not free:
        z = [Fraction(int(mat[i,-1]),int(den)) for i in range(len(even))]
        print("denominator, min, sum",lcm(*(v.denominator for v in z)),min(z),sum(z))
        print("types of size below the number of shell centers:",
              [(tuple(x for x in p if x>1),int(v)) for p,v in zip(even,z) if v<14520])
        assert all(sum(a*x for a,x in zip(row,z))==rhs for row,rhs in zip(A,b))
    else:
        for i,j in enumerate(piv):
            terms = [Fraction(int(mat[i,k]),int(den)) for k in [len(even)]+free]
            if any(t.denominator>1 for t in terms):
                print("sample integrality constraint",even[j],terms)
                break
```
