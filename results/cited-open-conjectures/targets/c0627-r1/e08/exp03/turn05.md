```python
from itertools import product
from collections import defaultdict
from math import comb
import numpy as np
from sympy import isprime, primitive_root

# Exact indexed N_56 for every starting shear table, split by lambda.
# Fourier inversion in the three right coordinates uses four prime fields;
# their product exceeds the number of all indexed 56-term subsequences.
A = [(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)]
J = [(0,1,2),(0,1,2),(0,1,2,3),(3,4),(3,4)]
cap = tuple(7*len(js) for js in J)
freq = np.array(list(product(range(8),repeat=3)),dtype=np.int64)
def shear(t,v):
    x,y,z = v
    return ((x+t*y)%8,(y+t*z)%8,(z+t*(x+t*y))%8)

groups = defaultdict(list)
bound = [0]*8
for l in range(8):
    for n in product(*(range((l*a)%8,h+1,8) for a,h in zip((-1,1,1,1,-2),cap))):
        if sum(n) != 56:
            continue
        groups[n[3:]].append(n[:3])
        v = 1
        for h,j in zip(cap,n):
            v *= comb(h,j)
        bound[l] += v

def residues(p):
    root = pow(int(primitive_root(p)),(p-1)//8,p)
    assert pow(root,4,p)==p-1 and 512*(p-1)**2 < 2**63
    roots = np.array([pow(root,i,p) for i in range(8)],dtype=np.int64)
    F = []
    for i,js in enumerate(J):
        bank = []
        for t in (range(8) if i else (0,)):
            f = np.zeros((cap[i]+1,512),dtype=np.int64)
            f[0] = 1
            h = 0
            for j in js:
                character = roots[(freq @ shear(t,A[j]))%8]
                for _ in range(7):
                    f[1:h+2] = (f[1:h+2]+f[:h+1]*character)%p
                    h += 1
            assert list(f[:,0]) == [comb(h,n)%p for n in range(h+1)]
            bank.append(f)
        F.append(np.stack(bank))
    result = np.zeros((8,64,64),dtype=np.int64)
    for (n3,n4),front in groups.items():
        lhs = np.zeros((8,8,512),dtype=np.int64)
        for n0,n1,n2 in front:
            u = F[0][0,n0]*F[1][:,n1]%p
            lhs += u[:,None,:]*F[2][None,:,n2,:]%p
        lhs = (lhs%p).reshape(64,512)
        rhs = ((F[3][:,None,n3,:]*F[4][None,:,n4,:])%p).reshape(64,512)
        result[n3%8] += (lhs @ rhs.T)%p
    return ((result%p)*pow(512,-1,p)%p).reshape(8,8,8,8,8)

Q = 1
counts = np.zeros((8,8,8,8,8),dtype=object)
p = (1<<25)+1
primes = []
while Q<=comb(98,56):
    p -= 8
    while not isprime(p):
        p -= 8
    R = residues(p).astype(object)
    counts += Q*(((R-counts)*pow(Q,-1,p))%p)
    Q *= p
    primes.append(p)
assert all(0<=counts[l].min()<=counts[l].max()<=bound[l] for l in range(8))
total = counts.sum(axis=0)
assert total.min()>0

def extrema(a):
    for value in (a.min(),a.max()):
        locs = np.argwhere(a==value)
        ts = tuple(map(int,locs[0]))
        print("  count",value,"number attaining",len(locs),"first shears",(0,)+ts,
              "indexed counts by lambda",tuple(counts[(slice(None),)+ts]))

print("CRT primes",primes,"product",Q,"bound",comb(98,56))
print("N56 over 4096 starting tables: distinct",len(set(total.flat)),"extrema:")
extrema(total)
print("lambda=0 indexed subtotal (unchanged by arbitrary row translations): extrema:")
extrema(counts[0])
print("per-lambda exact count ranges:",[(a.min(),a.max()) for a in counts])
for ts in [(0,0,0,0),(1,2,3,4)]:
    print("shears",(0,)+ts,"exact N56",total[ts],"by lambda",tuple(counts[(slice(None),)+ts]))
```
