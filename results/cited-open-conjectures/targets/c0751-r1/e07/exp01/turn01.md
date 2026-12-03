```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd

def shadow(k):
    return {
        -1: [3*i-1 for i in range(-k,k+2)],
         0: [2*i-1 for i in range(-3*k-2,3*k+4) if i!=1],
         1: [3*i+1 for i in range(-k-1,k+1)],
         2: [-1],
    }

def secants(k):
    A=shadow(k)
    pairs=defaultdict(list)
    for y,Y in combinations(A,2):
        for x,X in product(A[y],A[Y]):
            g=gcd(X-x,Y-y)
            pairs[((X-x)//g,(Y-y)//g)].append(((x,y),(X,Y)))
    return pairs

for k in (1,5,9,10,11):
    X,Z=shadow(1),shadow(k)
    cells={y:list(product(X[y],Z[y])) for y in X}
    D=cells[2][0]
    print("k",k,"layer sizes",[len(cells[y]) for y in X],
          "middle residues relative to apex",sorted({((x-D[0])%2,(z-D[1])%2) for x,z in cells[0]}))
    dirs=secants(k)
    print("nonhorizontal shadow secant multiplicities",sorted(Counter(map(len,dirs.values())).items()))
    if k==1:
        for d,p in sorted(dirs.items()):
            if len(p)==2:
                print(d,p)
    for c in (1,-1):
        H={y:sorted({x+c*z for x,z in cells[y]}) for y in X}
        print("pencil",c,"outer ranges/counts",[(min(H[y]),max(H[y]),len(H[y])) for y in (-1,1)],
              "middle range/count",(min(H[0]),max(H[0]),len(H[0])))
```
