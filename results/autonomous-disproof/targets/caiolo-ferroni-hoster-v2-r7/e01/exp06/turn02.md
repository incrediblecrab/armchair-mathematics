```python
from itertools import product
from math import comb
from collections import defaultdict

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def flag_kernel(R, h, H):
    # Theorem 4.9: convert product flag counts to gamma coefficients.
    d = (R-1)//2
    full = (1 << (R-1))-1
    K = defaultdict(lambda: [0]*(d+1))
    for T in range(full+1):
        w = [0]*(d+1)
        for S in range(1 << (R-2)):
            if not (S & (S << 1) or S & T):
                w[S.bit_count()] += (-1)**((full ^ S ^ T).bit_count())
        if not any(w):
            continue
        def walk(a, b, A, B, remaining):
            if not remaining:
                row = K[A,B]
                for j, v in enumerate(w):
                    row[j] += v
                return
            bit = remaining & -remaining
            r = bit.bit_length()
            for u in range(max(a,r-H), min(h,r-b)+1):
                v = r-u
                walk(u, v, A | ((1 << u) if 0<u<h else 0),
                     B | ((1 << v) if 0<v<H else 0), remaining ^ bit)
        walk(0,0,0,0,T)
    return K

def branch_flags(h, base, fixed_count=None):
    # Expand in e_i(n_1-base,...,n_s-base) * binom(s-max(2,i),k).
    # If s is fixed, omit the binomial factor.
    flags = {}
    for mask0 in range(1 << (h-1)):
        mask = mask0 << 1
        ranks = [r for r in range(1,h) if mask & (1 << r)]
        out = defaultdict(int)
        for m in range(1+(ranks[-1] if ranks else 0)):
            if fixed_count is not None and m > fixed_count:
                continue
            states = list(product(range(3),repeat=m))
            byrank = [[v for v in states if sum(v)==r] for r in ranks]
            cnt = [0]*(m+1)
            def walk(step, prev, seen):
                if step == len(ranks):
                    if all(prev):
                        for i in range(m+1):
                            if (seen & ((1<<i)-1)) == (1<<i)-1:
                                cnt[i] += base**(seen.bit_count()-i)
                    return
                for v in byrank[step]:
                    if all(a<=b for a,b in zip(prev,v)):
                        walk(step+1, v, seen | sum(1<<j for j,x in enumerate(v) if x==1))
            walk(0,(0,)*m,0)
            for i, val in enumerate(cnt):
                if fixed_count is None:
                    for k in range(m-i+1):
                        out[i,k] += val*C(max(2,i)-i,m-i-k)
                else:
                    out[i,0] += val*C(fixed_count-i,m-i)
        flags[mask] = {key:v for key,v in out.items() if v}
    return flags

def compute(R,h,H,base,counts):
    K = flag_kernel(R,h,H)
    FA, FB = (branch_flags(cap,base,s) for cap,s in zip((h,H),counts))
    rows = defaultdict(lambda: [0]*((R-1)//2+1))
    for (a,b), w in K.items():
        for I,u in FA[a].items():
            for J,v in FB[b].items():
                row = rows[I+J]
                for d,z in enumerate(w):
                    row[d] += u*v*z
    return {key:tuple(v) for key,v in sorted(rows.items()) if any(v)}

def show(R, base, rows):
    print("R",R,"base length",base,"nonzero basis rows",len(rows),
          "constant gamma",rows[0,0,0,0])
    if R==7 and base==3:
        print("rank 7 independent-length gamma certificate (i,j): vectors")
        for (i,k,j,l),v in rows.items():
            print((i,j),v)
    d = (R-1)//2
    for p,q in ([(0,1),(-1,2),(-1,1)] if R==6 else [(0,1),(-1,8),(-1,1),(-5,1)]):
        vals = [sum(x*p**j*q**(d-j) for j,x in enumerate(v)) for v in rows.values()]
        print((p,q), "scaled evaluation min/max", min(vals),max(vals),
              "positive/zero/negative", (sum(x>0 for x in vals),sum(x==0 for x in vals),sum(x<0 for x in vals)))
    leads = [v[-1] for v in rows.values()]
    print("leading gamma range",min(leads),max(leads))

for base in (3,2):
    rows6 = compute(6,3,4,base,(None,None))
    rows7 = compute(7,3,5,base,(2,3))
    if base==3:
        assert rows6[0,0,0,0]==(116,3263,5794)
        assert rows7[0,0,0,0]==(668,38852,161755,44224)
    show(6,base,rows6)
    show(7,base,rows7)
```
