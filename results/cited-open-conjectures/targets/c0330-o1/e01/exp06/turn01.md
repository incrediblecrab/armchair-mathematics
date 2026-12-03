```python
from itertools import product
from math import comb
import numpy as np

L, Q = 24, 20
NEG = -10**7
# An edgeless part is encoded as (0,b), not (1,b-1).
parts = [(a, d-a) for d in range(L+1) for a in range(d+1) if a != 1]
A, B = np.array(parts, dtype=np.int32).T
order = A+B
missing = A*B+B*(B-1)//2
no_univ = (order == 0) | ((B > 0) & (order >= 2))

def ak(k):
    if k <= 5: return k
    if k % 2: return 2**(k//2+1)-2
    return 3*2**(k//2-1)-2

def path_sat(k, m):
    if k == 3: return m//2
    if k == 4: return np.where(m%2, (m+3)//2, m//2)
    if k == 5: return (5*m+1)//6
    return m-m//ak(k)

def local(k, a, b, repair):
    ends = [(), ('C','I'), ('I','I')][repair]
    ac, bi = a-ends.count('C'), b-ends.count('I')
    f = [NEG]*(k+1)
    if min(ac,bi) < 0: return f
    for bits in product(range(2), repeat=len(ends)):
        xc = sum(v for v,t in zip(bits,ends) if t=='C')
        yi = sum(v for v,t in zip(bits,ends) if t=='I')
        for x in range(xc, min(k,ac+xc)+1):
            for y in range(yi, min(k-x,bi+yi)+1):
                z = x+y
                # Every selected component is traceable, even after one repair.
                p = (x>0)+y-int(bool(repair) and all(bits))
                if p > k-z+1: continue
                clique = a-x if y==0 else int(
                    repair==1 and bits==(0,1) and y==1)
                iso = int((z==0 and b>0) or (z==1 and (
                    (repair==1 and bits[0]) or (repair==2 and sum(bits)==1))))
                pair = 2 if repair and z==0 else 0
                f[z] = max(f[z], clique, iso, pair)
    return f

def conv(u, v):
    return np.array([max(u[:j+1]+v[j::-1]) for j in range(len(u))],
                    dtype=np.int32)

for k in range(3,13):
    F = np.array([[local(k,*t,r) for t in parts] for r in range(3)],
                 dtype=np.int32)
    reverse = [np.ascontiguousarray(t[:,::-1]) for t in F]
    counts = dict(tested=0, saturated=0, equal=0, below=0)
    best = [None,None]
    hit = None
    for i,(a,b) in enumerate(parts[1:],1):
        prev = np.array([0]+[NEG]*k, dtype=np.int32)
        for q in range(1,Q+1):
            n = q*(a+b)+order
            base = conv(prev,F[0,i])
            orig = (reverse[0]+base).max(axis=1)
            hi = n-ak(k)
            eligible = (hi>=4) & (q*missing[i]+missing>0)
            counts['tested'] += int(eligible.sum())
            if np.any(eligible & (hi>orig)):
                repairs = []
                for r,exists in [(1,a*b>0),(2,b>=2)]:
                    if exists:
                        repairs.append((reverse[0]+conv(prev,F[r,i])).max(axis=1))
                for r,exists in [(1,A*B>0),(2,B>=2)]:
                    repairs.append(np.where(exists,(reverse[r]+base).max(axis=1),n))
                s = np.minimum.reduce([hi,*repairs])
                valid = eligible & (s>=4) & (s>orig)
                if valid.any():
                    # Largest feasible s minimizes the edge gap: C(m,2)-sat(m,P_k)
                    # is strictly increasing throughout m>=a_k.
                    m = n-s
                    gap = m.astype(np.int64)*(m-1)//2-path_sat(k,m)-(q*missing[i]+missing)
                    counts['saturated'] += int(valid.sum())
                    counts['equal'] += int((valid & (gap==0)).sum())
                    counts['below'] += int((valid & (gap<0)).sum())
                    for h,ok in enumerate([valid,valid & no_univ[i] & no_univ]):
                        if not ok.any(): continue
                        j = int(np.argmin(np.where(ok,gap,2**60)))
                        record = (int(gap[j]),q,a,b,*parts[j],int(n[j]),int(s[j]),
                                  int(orig[j]),tuple(int(v[j]) for v in repairs))
                        if best[h] is None or record[0]<best[h][0]: best[h]=record
                        if record[0]<0 and hit is None: hit=record
            prev = base
    print("k",k,counts,"best(all, no universal)",best,"first hit",hit,flush=True)
```
