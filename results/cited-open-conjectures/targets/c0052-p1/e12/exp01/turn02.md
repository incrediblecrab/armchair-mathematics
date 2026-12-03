```python
from oddq4_experiment import *
from collections import Counter

# For r=r0+2n, r0 in {12,13}, write k=(B+C-b-c)/2.
# In entry(), the x column has degree <=k in n. The y,z columns
# have degrees <=B,C by binomial symmetry. The shift contributes
# binom(H,A) of degree A. Thus degree <= A+k+B+C <= 15.
# Here H>=A and the y,z half-increments are >=1; no boundary
# convention for a binomial changes anywhere on n>=0.
def newton_stack(r0, e):
    L = [mat(r0+2*n, e) for n in range(17)]
    out = []
    for j in range(17):
        out.append(L[0])
        L = [v-u for u,v in zip(L,L[1:])]
    assert not np.any(out[16])
    return np.vstack(out[:16])

stacks = {(r0,e):newton_stack(r0,e) for r0 in (12,13) for e in (0,1)}
finite, infinite, degrees, exceptional = Counter(), Counter(), Counter(), []
finite_bad, coefficient_bad, examples = [], [], {}
candidates = grid + [(2,7),(3,8),(3,7),(3,4),(1,5),(2,9),(1,10)]

def separator(D):
    a,b,c = D[...,0], D[...,1], D[...,2]
    for p,q in candidates:
        if np.all(q*q*a-p*q*b+p*p*c <= 0):
            return (p,q)
    return None

for beta,size,F in tails():
    for r in range(12-size,12):
        e = 1^((size+r)%2)
        D = mat(r,e) @ F
        s = separator(D)
        finite[s] += 1
        if not s:
            finite_bad.append((beta,r,pairfail(D.tolist())))
        for a,b,c in D:
            degrees["finite zero" if not (a or b or c) else
                    "finite positive quadratic" if c>0 else "finite other"] += 1
    for r0 in (12,13):
        e = 1^((size+r0)%2)
        D = (stacks[r0,e] @ F).reshape(16,len(states[e]),3)
        s = separator(D)
        infinite[s] += 1
        if s and s not in examples:
            examples[s] = (beta,r0)
        if not s:
            exceptional.append((beta,r0))
        nz = np.any(D != 0, axis=(0,2))
        degrees["identically zero family"] += int(np.sum(~nz))
        if np.any(nz):
            C = D[:,nz,2]
            good = np.all(C>=0,axis=0) & (C[0]>0)
            degrees["positive quadratic family on every n>=0"] += int(np.sum(good))
            degrees["needs leading-coefficient analysis"] += int(np.sum(~good))
            if not np.all(good) and len(coefficient_bad)<8:
                j = np.flatnonzero(nz)[np.flatnonzero(~good)[0]]
                coefficient_bad.append((beta,r0,states[e][j],D[:,j,2].tolist()))

print("r<12 separator counts",finite,"unresolved",finite_bad[:10])
print("r>=12 separator counts using all Newton differences",infinite)
print("first example for each tail separator",examples)
print("row degree certificates",degrees,"exceptions",coefficient_bad)
print("unresolved (beta,r0):",len(exceptional),exceptional[:40])
```
