```python
from itertools import permutations, product
from collections import Counter
from math import comb
import numpy as np

def gamma(L, d):
    s = d - 2
    g = []
    for i in range(s // 2 + 1):
        h = sum((-1)**j * comb(d+1, j) * L[i-j] for j in range(i+1))
        g.append(h - sum(comb(s-2*a, i-a)*v for a,v in enumerate(g)))
    return tuple(g)

# Direct trace for the prescribed H,A,B starting word, without symmetry reduction.
def direct(k):
    z = 2*k
    H_A, A_B, B_H = Counter(), Counter(), Counter()
    for a in range(z+1):
        for b in range(z-a+1):
            for c in range(z-a-b+1):
                h = a+b+c
                for d in range(z-h+1):
                    for e in range(z-h-d+1):
                        f = z-h-d-e
                        A = (a+d,b+e,c+f)
                        B = (a+e,b+f,c+d)
                        H_A[h,A] += 1
                        A_B[A,B] += 1
                        B_H[B,h] += 1
    return sum(v*sum(H_A[h,A]*B_H[B,h] for h in range(z+1))
               for (A,B),v in A_B.items())

base = [direct(k) for k in range(12)]
hb = [sum((-1)**j*comb(11,j)*base[i-j] for j in range(i+1)) for i in range(12)]
assert hb[9:] == [0,0,0] and hb[:9] == hb[:9][::-1]
print("H,A,B identity: L(0..11), h*, gamma:", base, hb[:9], gamma(base,10), flush=True)

# A marginal state records the unordered triple of pair totals. Starting at H
# gives an S3-invariant vector. Distinct consecutive matchings form a 6-cycle:
# every ordering of its three vertices on one side extends to an automorphism.
def matrices(z):
    Q = [(a,b,z-a-b) for a in range(z//3+1)
         for b in range(a,(z-a)//2+1)]
    idx = {p:i for i,p in enumerate(Q)}
    N = len(Q)
    K = np.zeros((N,N), dtype=object)
    D = np.zeros((N,1), dtype=object)
    X = np.zeros((N,z+1), dtype=object)
    end_cross = X.copy()
    end_mixed = X.copy()
    for i,(a,b,c) in enumerate(Q):
        D[i,0] = (a+1)*(b+1)*(c+1)
        for u,v,w in product(range(a+1),range(b+1),range(c+1)):
            X[i,u+v+w] += 1
            q = tuple(sorted((u+b-v,v+c-w,w+a-u)))
            K[i,idx[q]] += 1
        orders = set(permutations((a,b,c)))
        end_cross[i,:] = len(orders)*X[i,:]
        for x,y,t in orders:
            # Final hub selects both lanes of pair 1, neither of pair 2,
            # and one lane of pair 3; x,y,t are the respective pair totals.
            end_mixed[i,x:x+t+1] += (x+1)*(y+1)
    assert np.array_equal(K.sum(axis=1), D[:,0])
    return K,D,X,end_cross,end_mixed

# '=' repeats the last pair partition, '!' chooses either other partition.
# C/M are the two closure types: three crossing pairs or one crossing pair.
NMAX = 8
profiles = {}
for k in range((3*NMAX+2)//2+1):
    K,D,X,C,M = matrices(2*k)
    def visit(w,F):
        n = len(w)+1
        if k <= (3*n+2)//2:
            for tag,E in (("C",C),("M",M)):
                profiles.setdefault((w,tag),[]).append(int(np.sum(F*E)))
        if n < NMAX:
            visit(w+"=",D*F)
            visit(w+"!",K@F)
    visit("",X)
assert profiles["!","C"] == base[:5]

for n in range(1,NMAX+1):
    gs = {key:gamma(L,4+3*n) for key,L in profiles.items() if len(key[0])+1==n}
    neg = [(key,g) for key,g in gs.items() if min(g)<0]
    best = min(gs,key=lambda key:gs[key][-1])
    print("n, closure profiles, distinct gamma, neg profiles, zero entries, coordinate minima:",
          n,len(gs),len(set(gs.values())),len(neg),
          sum(v==0 for g in gs.values() for v in g[1:]),
          tuple(map(min,zip(*gs.values()))))
    print("  least last coefficient:", best, gs[best])
    for key,g in neg[:3]:
        print("  HIT:",key,"L",profiles[key],"gamma",g)
```
