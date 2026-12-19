```python
from pathlib import Path
src = r'''
from itertools import combinations
from functools import lru_cache
from math import gcd, isqrt, comb
from collections import Counter, defaultdict

def primes(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0: n//=p
        p+=1
    if n>1: yield n
primes=lru_cache(None)(lambda n, fn=primes: tuple(fn(n)))

def insert(b,x):
    while x:
        k=x.bit_length()-1
        if k not in b:
            b[k]=x
            return True
        x ^= b[k]
    return False

@lru_cache(None)
def symbol(x,p):
    assert x
    v=0
    while x%p==0: x//=p; v^=1
    return v | ((x%8//2 if p==2 else int(pow(x%p,(p-1)//2,p)!=1))<<1)

@lru_cache(None)
def dual(rows,width):
    return tuple(m for m in range(1,1<<width)
                 if all((r&m).bit_count()%2==0 for r in rows))

def local(A,B,p):
    w=3 if p==2 else 2
    basis={}
    def add(a,b):
        insert(basis,symbol(a,p) | symbol(b,p)<<w)
    add(A*B,-A)
    add(A,A*(A-B))
    # For p=2, x=X/4 also samples the only relevant negative valuation.
    R=(0,4*A,4*B) if p==2 else (0,A,B)
    power=1
    while len(basis)<w:
        for root in R:
            for u in ((1,3,5,7) if p==2 else range(1,p)):
                a=root+power*u
                b=a-R[1]; c=a-R[2]
                if a and b and c:
                    sa=symbol(a,p); sb=symbol(b,p)
                    if sa^sb==symbol(c,p):
                        insert(basis,sa | sb<<w)
                        if len(basis)==w: break
            if len(basis)==w: break
        power*=p
        if power>16*p*p*(1+max(R)) and len(basis)<w:
            raise ArithmeticError((A,B,p,basis))
    return dual(tuple(sorted(basis.values())),2*w)

def selmer(A,B):
    ps=sorted(set((2,)+primes(A)+primes(B)+primes(B-A)))
    # Real condition: first component positive; second sign unrestricted.
    generators=[(p,0) for p in ps if (A*B)%p==0]
    generators += [(-1,1)]+[(p,1) for p in ps if A*(B-A)%p==0]
    eq={}
    for p in ps:
        w=3 if p==2 else 2
        cols=[symbol(g,p)<<(w*k) for g,k in generators]
        for m in local(A,B,p):
            insert(eq,sum((((m&c).bit_count()&1)<<j) for j,c in enumerate(cols)))
    return len(generators)-len(eq)-2

def make_shapes():
    sq=[1]*(57*57)
    for h in range(2,57):
        for k in range(h*h,len(sq),h*h): sq[k]=h
    by=defaultdict(list)
    for b,c,d in combinations(range(1,57),3):
        A,B=d*(c-b),c*(d-b)
        h=sq[gcd(A,B)]
        by[A//h**2,B//h**2].append((b,c,d))
    return by

def tors_bound(A,B):
    n=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59):
        if A*B*(A-B)%p:
            cnt=p+1+sum((lambda t: 0 if not t else 1 if t==1 else -1)(
                pow(x*(x-A)*(x-B)%p,(p-1)//2,p)) for x in range(p))
            n=gcd(n,cnt)
            if n==4: break
    return n
'''
Path("overlap57.py").write_text(src)
exec(src)
import ctypes.util
print("Optional local libraries:",{k:ctypes.util.find_library(k) for k in ("pari","ec","flint")})
by=make_shapes()
ranks={}
for A,B in by:
    ranks[A,B]=selmer(A,B)
assert min(ranks.values())>=0
with open("selmer57.txt","w") as f:
    for (A,B),r in sorted(ranks.items()): print(A,B,r,file=f)
for r in sorted(set(ranks.values())):
    keys=[key for key,v in ranks.items() if v==r]
    print("Selmer upper bound",r,"models, oriented shapes, same-model placement pairs:",
          len(keys),sum(len(by[k]) for k in keys),
          sum(comb(sum(57-d for b,c,d in by[k]),2) for k in keys))
print("Rank-zero torsion bounds by oriented shape:",
      Counter({t:sum(len(by[k]) for k in by if ranks[k]==0 and tors_bound(*k)==t)
               for t in set(tors_bound(*k) for k in by if ranks[k]==0)}))
```
