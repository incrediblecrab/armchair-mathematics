```python
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, gcd
import numpy as np

def det3(rows):
    (a,b,c), (d,e,f), (g,h,i) = rows
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def facets(w):
    # Drop x_3: in degree m it is recovered as m - x_0 - x_1 - x_2.
    V = [tuple(int(i == k) for k in range(3)) + (0,) for i in range(4)]
    V += [tuple(w[g ^ k] for k in range(3)) + (1,) for g in range(4)]
    H = set()
    for p, *others in combinations(V, 4):
        rows = [tuple(a-b for a,b in zip(v,p)) for v in others]
        n = tuple((-1)**i * det3([r[:i]+r[i+1:] for r in rows]) for i in range(4))
        d = gcd(*n)
        if not d:
            continue
        n = tuple(x//d for x in n)
        dots = [sum(a*b for a,b in zip(n,v)) for v in V]
        b = sum(a*c for a,c in zip(n,p))
        if max(dots) == b:
            H.add(n + (b,))
        elif min(dots) == b:
            H.add(tuple(-x for x in n) + (-b,))
    return np.array(sorted(H), dtype=np.int64)

def enumerate_traces(w, H, m):
    L = [0]*4
    for j in range(m+1):
        lo, hi = j*min(w), m-j+j*max(w)
        X = np.indices((hi-lo+1,)*3, dtype=np.int64).reshape(3,-1).T + lo
        inside = np.all(X @ H[:,:3].T <= m*H[:,4] - j*H[:,3], axis=1)
        X = X[inside]
        a,b,c = X.T
        d = m-a-b-c
        L[0] += len(X)
        for g, fixed in enumerate(((a==b)&(c==d), (a==c)&(b==d), (a==d)&(b==c)), 1):
            L[g] += int(np.count_nonzero(fixed))
    return L

def fixed(w, g, m):
    if m % 2:
        return 0
    s = w[0] + w[g]
    a,b = sorted((s,1-s))
    return sum((m-j+j*b)//2 - (j*a-1)//2 for j in range(m+1))

seed = (2,0,0,-1)
reps = [w[::-1] for w in combinations_with_replacement(range(-3,4),4) if sum(w)==1]
reps = [seed] + [w for w in reps if w != seed]
# Coefficients in z=q^2: (1-z)^5 and (1-z)^3(1+z)^2.
D = [[(-1)**i * comb(5,i) for i in range(6)]] + [[1,-1,-2,2,1,-1]]*3
records = []
for w in reps:
    H = facets(w)
    direct = [enumerate_traces(w,H,m) for m in range(6)]
    diff = [r[0] for r in direct[:5]]
    coeff = []
    while diff:
        coeff.append(diff[0])
        diff = [b-a for a,b in zip(diff,diff[1:])]
    L = [[sum(c*comb(m,i) for i,c in enumerate(coeff) if i<=m)] +
         [fixed(w,g,m) for g in (1,2,3)] for m in range(13)]
    assert L[:6] == direct, (w, L[:6], direct)
    rows = []
    for k in range(13):
        A = [sum(di*L[k-2*i][g] for i,di in enumerate(D[g]) if 2*i<=k)
             for g in range(4)]
        a,b,c,d = A
        nums = [a+b+c+d, a+b-c-d, a-b+c-d, a-b-c+d]
        assert all(x%4==0 for x in nums)
        mult = tuple(x//4 for x in nums)
        if k>=10:
            assert not any(A)
        else:
            rows.append((tuple(A),mult))
            records.append((w,k,tuple(A),mult))
    if w == seed:
        print("Seed fixed counts (id,1,2,3), m=0..5:", direct)
        print("Seed k | traces (id,1,2,3) | multiplicities (triv,ker1,ker2,ker3)")
        for k,(A,mult) in enumerate(rows):
            print(k,A,mult)

print("Representatives:",len(reps),"labeled vectors:",sum(len(set(permutations(w))) for w in reps))
print("k | trivial min..max | nontrivial min..max")
for k in range(10):
    M = [r[3] for r in records if r[1]==k]
    nontriv = [v for row in M for v in row[1:]]
    print(k,(min(r[0] for r in M),max(r[0] for r in M)),(min(nontriv),max(nontriv)))
negative = [(w,k,A,i,v) for w,k,A,M in records for i,v in enumerate(M) if v<0]
print("Negative multiplicities:",len(negative),"first certificate:",next(iter(negative),None))
```
