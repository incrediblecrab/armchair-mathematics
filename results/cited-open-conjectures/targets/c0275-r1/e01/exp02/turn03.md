```python
from itertools import combinations
from collections import deque
from math import comb
import numpy as np
from sympy import isprime

# Test the entire polynomial for the same nine decones, not just q=2.
P = [None, (0,0,1), (2,0,1), (7,0,1), (1,1,1), (4,1,1),
     (11,1,1), (8,2,5), (77,7,17), (69,5,12)]
resolved = {(1,2,3):1, (1,5,7):-1, (1,6,8):1, (2,4,7):1,
            (2,6,9):-1, (3,4,8):-1, (3,5,9):1, (4,5,6):1, (7,8,9):1}

def det3(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))

chi = {}
for I in combinations(range(1,11),4):
    if I[-1] == 10:
        J = I[:3]
        v = det3(*(P[j] for j in J))
        assert (v == 0) == (J in resolved)
        chi[I] = resolved[J] if not v else (v>0)-(v<0)
    else:
        chi[I] = 0

def bracket(I):
    if len(set(I)) != 4:
        return 0
    return chi[tuple(sorted(I))]*(-1)**sum(a>b for a,b in combinations(I,2))

for new, seq in [(11,(10,1,2,3)),(12,(11,-4,5,6))]:
    assert bracket(tuple(map(abs,seq)))
    for J in combinations(range(1,new),3):
        terms = [bracket(J+(abs(i),)) * (1 if i>0 else -1) for i in seq]
        chi[J+(new,)] = next((v for v in terms if v),0)

E = (1<<12)-1
coc = set()
for J in combinations(range(1,13),3):
    sig = [bracket(J+(e,)) for e in range(1,13)]
    a = sum(1<<j for j,s in enumerate(sig) if s>0)
    b = sum(1<<j for j,s in enumerate(sig) if s<0)
    coc.update(((a,b),(b,a)))

faces = {(0,0)}
queue = deque(faces)
while queue:
    a,b = queue.popleft()
    for u,v in coc:
        if a&v or b&u:
            continue
        f = (a|u,b|v)
        if f not in faces:
            faces.add(f)
            queue.append(f)
faces.remove((0,0))
topes = sorted(a for a,b in faces if a|b == E)

def polynomial_matrix(gi):
    g = 1<<(gi-1)
    inf = [(a,b) for a,b in coc if not (a|b)&g]
    B = [t for t in topes if t&g and
         not any(not ((a&~t)|(b&t)) for a,b in inf)]
    assert len(B) == 64
    counts = np.zeros((4,64,64),dtype=np.int64)
    for a,b in faces:
        if not a&g:
            continue
        k = 3-(E^(a|b)).bit_count()
        assert 0 <= k <= 3
        incident = [i for i,t in enumerate(B) if not ((a&~t)|(b&t))]
        if incident:
            counts[k][np.ix_(incident,incident)] += 1
    dist = np.array([[(t^u).bit_count() for u in B] for t in B])
    C = np.zeros((7,64,64),dtype=np.int64)
    for k in range(4):
        assert not np.any(counts[k][dist>3-k])
        for d in range(4-k):
            h = counts[k]*(dist==d)
            for j in range(k+1):
                C[d+2*j] += (-1)**(d+k-j)*comb(k,j)*h
    assert np.array_equal(C[6],np.eye(64,dtype=np.int64))
    assert np.array_equal(C[0],np.eye(64,dtype=np.int64))
    return C

matrices = [polynomial_matrix(i) for i in range(1,10)]
row_bounds = [int(np.abs(C).sum(axis=(0,2)).max()) for C in matrices]
print("Max row sum of entry coefficient l1 norms, by g:",row_bounds)
print("Traces at q=2:",[sum(int(c.trace())*2**j for j,c in enumerate(C))
                         for C in matrices],flush=True)

# The Leibniz expansion bounds ||det S||_1 by the product of row sums.
# Thus this bounds every coefficient of det S minus the predicted polynomial.
bound = max(row_bounds)**64 + 11**15 * 3**21
primes, modulus = [], 1
p = 1+33*(10**9//33)
while modulus <= bound:
    p += 33
    if isprime(p):
        primes.append(p)
        modulus *= p
assert max(primes) < 2**30
print("CRT primes:",primes)
print("Coefficient bound:",bound,"CRT modulus:",modulus,flush=True)

def specialize(C,x,p):
    A = C[-1].copy()
    for c in C[-2::-1]:
        A = (A*x+c)%p
    return A

def rankmod(A,p):
    # All products fit in signed int64 because p < 2**30.
    r = 0
    for j in range(A.shape[1]):
        hits = np.flatnonzero(A[r:,j])
        if not len(hits):
            continue
        i = r+int(hits[0])
        if i != r:
            A[[r,i]] = A[[i,r]]
        row = A[r,j:]*pow(int(A[r,j]),-1,p)%p
        A[r+1:,j:] = (A[r+1:,j:]-A[r+1:,j:j+1]*row)%p
        r += 1
        if r == len(A):
            break
    return r

hist = {3:{},11:{}}
for p in primes:
    for n,multiplicity in [(3,21),(11,15)]:
        a = 2
        while (z := pow(a,(p-1)//n,p)) == 1:
            a += 1
        assert pow(z,n,p) == 1
        for e in range(1,n):
            x = pow(z,e,p)
            for gi,C in enumerate(matrices,1):
                r = rankmod(specialize(C,x,p),p)
                hist[n][r] = hist[n].get(r,0)+1
                assert r <= 64-multiplicity, (p,n,x,gi,r)

# A nullity of m at x implies (q-x)^m divides the determinant.
# S(-q) is similar to S(q) via the diagonal (-1)^popcount(tope).
# Thus both signs of all primitive 3rd and 11th roots have the required
# multiplicities. These account for 2*(2*21+10*15)=384 degrees; C[6]=I
# makes the determinant monic of degree 384. This proves equality mod p.
# The CRT modulus then lifts coefficientwise equality to Z[q].
print("Ranks over all (prime, root, g) specializations:",hist)
print("Certified in Z[q] for g=1,...,9: det S = [11]_(q^2)^15 [3]_(q^2)^21.")
```
