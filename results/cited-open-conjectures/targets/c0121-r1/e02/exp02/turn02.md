```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, factorial

# X=x2, Y=x4, Z=x6. Generate only the requested fan blocks:
# [x1^(-L) x3^(-h) x5^(-k) x7^(-N)] M.
# In p19 the four groups are A, B, (1+X/Y)/(X*x3), (1+Z/Y)/(Z*x5).
# The other factors are 1/X+x3*A, (x3+x5)/Y, 1/Z+x5*B.
def fan_block(a,b,c,d,h,k,L,N):
    F = defaultdict(int)
    for l in range(min(b,L)+1):       # copies of x3*A
        for r in range(min(d,N)+1):   # copies of x5*B
            for s in range(c+1):      # copies of x3/Y
                m, n = L-l, N-r
                i, j = h+l+s, k+r+c-s
                assert m+n+i+j == a
                w = factorial(a) // (factorial(m)*factorial(n)*factorial(i)*factorial(j))
                w *= comb(b,l)*comb(d,r)*comb(c,s)
                for t in range(i+1):
                    for z in range(j+1):
                        q = -c-t-z
                        v = w*comb(i,t)*comb(j,z)
                        for p in range(L+1):
                            x = -h-b-s+t-p
                            vp = v*comb(L,p)
                            for e in range(N+1):
                                F[x,q,-k-d-c+s+z-e] += vp*comb(N,e)
    return dict(F)

# Ordinary polynomial long division, monic in Y, after a Laurent shift.
def div1(P, axis):
    rows = [{} for _ in range(1+max(q for x,q,z in P))]
    for (x,q,z),v in P.items():
        rows[q][x,z] = v
    Q = {}
    dx,dz = (1,0) if axis == 'X' else (0,1)
    for q in range(len(rows)-1,0,-1):
        lower = rows[q-1]
        for (x,z),v in rows[q].items():
            if v:
                Q[x,q-1,z] = v
                key = x+dx,z+dz
                lower[key] = lower.get(key,0)-v
    assert not any(rows[0].values()), ("nonzero remainder", axis, rows[0])
    return Q

def mul1(Q, axis):
    P = defaultdict(int)
    dx,dz = (1,0) if axis == 'X' else (0,1)
    for (x,q,z),v in Q.items():
        P[x,q+1,z] += v
        P[x+dx,q,z+dz] += v
    return dict(P)

stats = defaultdict(Counter)
widths = Counter()
best = {}
failures = []
for a in range(3,8):
    S = stats[a]
    for b,c,d in product((1,2), repeat=3):
        if a+b+c+d > 11:
            continue
        S["products"] += 1
        for h in range(1,a-c):
            for k in range(1,a-c-h+1):
                S["layers"] += 1
                # Necessarily L+N=a-c-h-k by the four factor expansions.
                for L in range(a-c-h-k+1):
                    N = a-c-h-k-L
                    F = fan_block(a,b,c,d,h,k,L,N)
                    sx,sy,sz = map(min,zip(*F))
                    P = {(x-sx,q-sy,z-sz):v for (x,q,z),v in F.items()}
                    Q = P
                    divisors = 'X'*h + 'Z'*k
                    for axis in divisors:
                        Q = div1(Q,axis)
                    assert all(v > 0 for v in Q.values())
                    back = Q
                    for axis in reversed(divisors):
                        back = mul1(back,axis)
                    assert back == P, (a,b,c,d,h,k,L,N)
                    rows = defaultdict(dict)
                    for (x,q,z),v in Q.items():
                        rows[x+sx,z+sz][q+sy] = v
                    for (x,z),row in rows.items():
                        lo,hi = min(row),max(row)
                        seq = tuple(row.get(q,0) for q in range(lo,hi+1))
                        key = ((a,b,c,d),(h,k),(-L,x,z,-N))
                        S["slices"] += 1
                        widths[len(seq)] += 1
                        mode = seq.index(max(seq))
                        gap = 0 in seq
                        nonuni = (any(i>j for i,j in zip(seq[:mode],seq[1:mode+1]))
                                  or any(i<j for i,j in zip(seq[mode:],seq[mode+1:])))
                        S["gaps"] += gap
                        S["nonunimodal"] += nonuni
                        if (gap or nonuni) and len(failures)<5:
                            failures.append(("shape",key,lo,seq))
                        for q,(u,v,w) in enumerate(zip(seq,seq[1:],seq[2:]),lo+1):
                            if not u*w:
                                continue
                            S["centers"] += 1
                            S["negative"] += v*v < u*w
                            S["equality"] += v*v == u*w
                            ratio = Fraction(v*v,u*w)
                            if a not in best or ratio < best[a][0]:
                                best[a] = (ratio,key,q,(u,v,w),lo,seq)
                            if v*v < u*w and len(failures)<5:
                                failures.append(("minor",key,q,(u,v,w),lo,seq))
total = Counter()
for a,S in sorted(stats.items()):
    total.update(S)
    print("a",a,dict(S),"min ratio",str(best[a][0]) if a in best else None,flush=True)
print("TOTAL",dict(total),"widths",sorted(widths.items()))
print("Minimum: (ratio, (powers,(h,k),exps(x1,x2,x6,x7)), center, triple, first q, full slice)")
print(min(best.values()) if best else None)
print("Failures:",failures)
```
