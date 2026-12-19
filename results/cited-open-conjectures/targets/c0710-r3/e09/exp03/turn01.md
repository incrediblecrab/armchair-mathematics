```python
from itertools import combinations
from functools import reduce
from math import gcd, prod, isqrt
from pathlib import Path
from shutil import which
from sympy import factorint

U = (0,1,3,11,22,25,32,36,41,42,48,49,55)
def shape(A):
    A = sorted(A)
    g = reduce(gcd, (x-A[0] for x in A[1:]))
    B = tuple((x-A[0])//g for x in A)
    return min(B, tuple(B[-1]-x for x in reversed(B)))

print("local input files", sorted(p.name for p in Path.cwd().iterdir() if p.is_file())[:80])
print("optional arithmetic tools", {k:which(k) for k in ("gp","sage","magma","Magma")})
placements = sorted({tuple(k+x for x in A) for A in (U,tuple(55-i for i in reversed(U))) for k in (0,1)})
print("57-term placements including reversal", placements)
print("residues mod 17", sorted({i%17 for i in U}), "squares", sorted({x*x%17 for x in range(17)}))
print("benchmark", [(i,isqrt(1+24*i)) for i in range(57) if isqrt(1+24*i)**2==1+24*i])
seeds = {
 "T": (0,1,11,13,30,45), "rank-one pair union": (0,1,12,23,24),
 "symmetric example": (0,2,11,15,24,26),
 "recip1": (0,2,9,10,27,34), "recip2": (0,3,5,27,30,35),
 "recip3": (0,10,15,18,25,42), "recip4": (0,16,17,18,25,50),
 "recip5": (0,18,25,26,27,50), "join left": (0,2,5,7,15,22),
 "join right": (0,2,7,11,18,23)}
for name,A in seeds.items():
    print(name,[B for B in combinations(U,len(A)) if shape(A)==shape(B)])
for n in (5,6):
    C = list(combinations(U,n))
    sym = [B for B in C if all(x+y==B[0]+B[-1] for x,y in zip(B,reversed(B)))]
    print(n,"subsets",len(C),"distinct primitive shapes",len({shape(B) for B in C}),"symmetric subsets",sym)

# Map t=-a/q to X=K/(t-c), sending a branch point to infinity.
# If D=prod(c-i), K=D/h^2 and K/(c-i) integral, the new odd model
# has monic RHS prod(X+K/(c-i)); the two target disks are above X=0.
models=[]
for B in [(1,3,22,25,48,55),(0,1,3,11,22,25,32,36)]:
    choices=[]
    for c in B:
        ds=[c-i for i in B if i!=c]
        D=prod(ds)
        h=prod(int(p)**(min(int(factorint(abs(D//d)).get(p,0)) for d in ds)//2)
               for p in factorint(abs(D)))
        K=D//h**2
        e=tuple(sorted(-K//d for d in ds))
        assert all((-K)%d==0 for d in ds) and isqrt(prod(-z for z in e))**2==prod(-z for z in e)
        choices.append((max(map(abs,e)),abs(K),c,K,e))
    _,_,c,K,e=min(choices)
    places=sorted({2}|{int(p) for x,y in combinations(e,2) for p in factorint(abs(x-y))})
    models.append((c,K,e,places))
    print("branch set",B,"c,K,roots,bad-prime candidates",models[-1],
          "P0",(0,isqrt(prod(-z for z in e))),"good at 17",len(set(z%17 for z in e))==len(e))
```
