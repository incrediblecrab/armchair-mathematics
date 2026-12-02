```python
from pathlib import Path
import sys
work = Path("eight_hosts_ol82ce_d").resolve()
sys.path.insert(0, str(work))
from eight import *

geometry = r'''
from eight import *
from itertools import combinations
from functools import reduce

def eqs(T, degree):
    m = T[0] or 1
    ds = forms(T)[0]
    A = {(sum(int(ds[i][0]*m) for i in I) % m,
          tuple(map(sum, zip(*(ds[i][1:] for i in I)))))
         for I in combinations_with_replacement(range(8), degree)}
    E = set()
    for (c,a),(e,b) in combinations(sorted(A),2):
        u = tuple(x-y for x,y in zip(a,b))
        if not any(u):
            continue
        if next(x for x in u if x) < 0:
            u = tuple(-x for x in u)
            c,e = e,c
        E.add((u,(e-c)%m))
    return E

@lru_cache(None)
def cols(p,r):
    return tuple(combinations(range(p),r))

@lru_cache(None)
def recipe(p,r):
    old = {J:i for i,J in enumerate(cols(p,r))}
    return tuple(tuple((old[J[:i]+J[i+1:]],j,(-1)**(r+i))
                       for i,j in enumerate(J)) for J in cols(p,r+1))

def extend(w,a,R):
    z = tuple(sum(w[i]*a[j]*s for i,j,s in terms) for terms in R)
    k = reduce(gcd,z,0)
    if k == 0:
        return None, 0
    d = k if next(v for v in z if v)>0 else -k
    return tuple(x//d for x in z), k

def geometry(T):
    # Primitive Pluecker coordinates key a rational row space W. The stored
    # indices are all possible gcds of maximal minors of independent rows.
    p = len(forms(T)[0][0])-1
    E = eqs(T,2)
    normals = sorted({a for a,c in E})
    layers = [{(1,):{1}}]
    for r in range(p):
        new = defaultdict(set)
        R = recipe(p,r)
        for w,indices in layers[-1].items():
            for a in normals:
                v,k = extend(w,a,R)
                if k:
                    new[v].update(k*i for i in indices)
        layers.append(dict(new))
    return layers

def transversal(T,r,w,indices):
    p = len(forms(T)[0][0])-1
    m = T[0] or 1
    _,i = min((abs(y),i) for i,y in enumerate(w) if y)
    J = cols(p,r)[i]
    # Set nonpivot coordinates to zero. This transversal meets every
    # connected component of the solution torus. Cramer's rule bounds its
    # common denominator together with the denominator of the constants.
    orders = {m*d for t in indices for d in range(1,abs(w[i])*t+1)
              if (abs(w[i])*t)%d == 0}
    return J, sorted(orders)

def orbit_count(m,N,r):
    # Count tuples v/N with lcm(m,ord(v/N))=N, modulo units fixing 1/m.
    def mu(d):
        k=0
        for p in range(2,d+1):
            if d%p==0:
                d//=p
                if d%p==0: return 0
                k+=1
        return (-1)**k
    L=N//m
    exact=sum(mu(d)*(N//d)**r for d in range(1,L+1) if L%d==0)
    units=sum(gcd(u,N)==1 and (u-1)%m==0 for u in range(1,N+1))
    assert exact%units==0
    return exact//units
'''
(work/"geom8.py").write_text(geometry)
from geom8 import *
import pickle
Ts = list(templates())
allgeo={}
for i,T in enumerate(Ts):
    layers=geometry(T)
    allgeo[T]=layers
    costs=[sum(orbit_count(T[0] or 1,N,r)
               for w,idx in layer.items()
               for N in transversal(T,r,w,idx)[1]) for r,layer in enumerate(layers)]
    print(i,T,"flats",list(map(len,layers)),"torsion_orbits_before_rank_filter",costs,flush=True)
with (work/"geometry.pkl").open("wb") as out:
    pickle.dump(allgeo,out)
```
