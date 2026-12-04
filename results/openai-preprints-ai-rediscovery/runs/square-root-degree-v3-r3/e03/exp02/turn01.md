```python
import itertools
import numpy as np
from fractions import Fraction as Q

# Truth-table bit x_j=1 is sign -1. In each antipodal pair use x<16 first.
x = np.arange(32)
W = np.array([[(-1)**int(s & int(v)).bit_count() for s in range(32)] for v in x], dtype=np.int16)
tab = 1 - 2*((np.arange(65536)[:,None] >> np.arange(16)) & 1)
a = (tab.astype(np.int16) @ W[:16])  # exact coefficients, in sixteenths
u = a[:,1]
r = a[:,[2,4,8,16]].sum(axis=1)
c = a[:,31]
def arg(obj, mask):
    ix = np.flatnonzero(mask)
    j = ix[np.argmax(obj[ix])]
    return int(obj[j]), int(j)
def show(j):
    return (hex(j), tuple(map(int,a[j,[1,2,4,8,16,31]])))
for w in (-1,0,1,2,3):
    val,j = arg(r+w*u, np.ones(len(c),bool))
    print("pivot weight",w,"maximum",Q(val,16),"witness",show(j))
print("pivot absent, cap three maximum",Q(arg(r+u,c==0)[0],16))

# Optimize a second glue on the original pivot. The first-level selector is
# shared across the two parents. Use four private variables per leaf, except
# equal quartic supports across corresponding leaves when needed for matching.
M = {(w,int(k)):arg(r+w*u,c==k) for w in (-1,1,3) for k in set(c)}
opts = []
for k,l in itertools.product(sorted(set(c)),repeat=2):
    leaves = [M[3,int(k)],M[1,int(l)],M[1,int(k)],M[-1,int(l)]]
    opts.append((sum(v for v,j in leaves),int(k),int(l),[j for v,j in leaves]))
v,k,l,js = max(opts)
print("two glues, separate four-sets, matched by slot:",Q(v,64),
      "top numerators",k,l,"leaves",list(map(show,js)))

# Exact strict gain with one glue: G follows the pivot unless all four other
# signs oppose it; H is independent 3-majority. Embed on disjoint nonpivot bits.
N=9
def par(v,j): return 1-2*((v>>j)&1)
def gh(v):
    i=par(v,0)
    b=[par(v,j) for j in range(1,5)]
    G=-i if all(z==-i for z in b) else i
    H=1 if sum(par(v,j) for j in (5,6,7))>0 else -1
    return G,H
def coeffs(vals):
    z=list(vals)
    for j in range(N):
        for m in range(1<<N):
            if not (m>>j)&1:
                b=z[m^(1<<j)]
                z[m],z[m^(1<<j)]=z[m]+b,z[m]-b
    return [Q(v,1<<N) for v in z]
gs,hs=zip(*(gh(v) for v in range(1<<N)))
fs=[(gs if par(v,0)==par(v,8) else hs)[v] for v in range(1<<N)]
for name,vs in [('G',gs),('H',hs),('F',fs)]:
    z=coeffs(vs)
    sing=[z[1<<j] for j in range(N)]
    print(name,"degree",max(s.bit_count() for s,a_s in enumerate(z) if a_s),
          "L",sum(sing),"singletons",','.join(map(str,sing)))
```

