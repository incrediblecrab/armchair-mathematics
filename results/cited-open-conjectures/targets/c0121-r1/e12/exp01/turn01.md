```python
from math import comb, factorial, gcd
from fractions import Fraction
from random import Random
from collections import defaultdict
from functools import lru_cache

intervals = ((2, 4), (5, 9), (2, 9), (1, 9))
F = [factorial(i) for i in range(100)]
def falling(n, a):
    return F[n] // F[n-a] if n >= a else 0

def experiment(m, family):
    a,b,c,d = powers = ((m,m+1,2*m,1), (m+1,m,2*m,m))[family]
    D, N = sum(powers), a+b
    rng = Random(260109312 + 100*m + family)
    slots = [tuple(range(lo, hi+1)) for (lo,hi),p in zip(intervals,powers) for _ in range(p)]
    inside = [tuple(x for x in slot if x in (4,5)) for slot in slots]
    outside = [tuple(x for x in slot if x not in (4,5)) for slot in slots]

    @lru_cache(None)
    def ways(i, need):
        if not 0 <= need <= D-i:
            return 0
        if i == D:
            return 1
        return len(inside[i])*ways(i+1, need-1) + len(outside[i])*ways(i+1, need)

    def sample(r):
        need = N+r
        k = [0]*10
        for i in range(D):
            w = len(inside[i])*ways(i+1, need-1)
            if rng.randrange(ways(i, need)) < w:
                k[rng.choice(inside[i])] += 1
                need -= 1
            else:
                k[rng.choice(outside[i])] += 1
        assert need == 0
        return (r,) + tuple(k[i-1]+k[i] for i in (2,3,7,8,9))

    layers = []
    used = set()
    while len(layers) < 32:
        rs = list(range(1, c+d))
        rng.shuffle(rs)
        for r in rs:
            key = sample(r)
            if key not in used:
                layers.append(key)
                used.add(key)
            if len(layers) == 32:
                break

    rows = triples = cancellation = nz = 0
    best = None
    witness = None
    failures = []
    for r,s2,s3,s7,s8,s9 in layers:
        S = N+r
        k1 = D-S-s7-s9-s3
        k2,k3 = s2-k1,s3-s2+k1
        assert min(k1,k2,k3) >= 0
        fixed = (a+c-s2, -s3, r, -s7, -s8, -s9)
        plane = {}
        negterms = {}
        for j in range(s7+1):
            tail = (j, s7-j, s8-s7+j, s9-s8+s7-j)
            if min(tail) < 0:
                continue
            denom0 = F[k1]*F[k2]*F[k3]
            for z in tail:
                denom0 *= F[z]
            base = falling(D-k1-a-b,c)*F[d]
            dividend = []
            for h in range(S+1):
                # k4=h, k5=S-h. Formula (4.4) on the unique fan allocation.
                top = base*falling(k2+k3+h,a)*falling(S-h+s7+s9,b)
                denom = denom0*F[h]*F[S-h]
                val, rem = divmod(top, denom)
                assert rem == 0
                dividend.append(val)
            # Strip L^(-k3-S) R^(-j-S); divide the homogeneous form by (L+R)^r.
            quotient = []
            for u in range(N+1):
                val = sum((-1)**t * comb(r+t-1,t)*dividend[u-t] for t in range(u+1))
                assert val >= 0
                quotient.append(val)
                if val:
                    q,v = -k3-r-u, -j-S+u
                    assert (q,v) not in plane
                    plane[q,v] = val
                    negterms[q,v] = sum(dividend[u-t] > 0 for t in range(1,u+1,2))
            assert all(dividend[h] == sum(comb(r,t)*quotient[h-t]
                                           for t in range(max(0,h-N),min(h,r)+1))
                       for h in range(S+1))
        assert plane
        nz += len(plane)
        for axis in (0,1):
            lines = defaultdict(dict)
            for pt,val in plane.items():
                lines[pt[1-axis]][pt[axis]] = val
            for other,line in lines.items():
                rows += 1
                start,stop = min(line),max(line)
                seq = [line.get(i,0) for i in range(start,stop+1)]
                peak = seq.index(max(seq))
                uni = (seq[:peak+1] == sorted(seq[:peak+1]) and
                       seq[peak:] == sorted(seq[peak:],reverse=True))
                if not uni or 0 in seq:
                    failures.append(("shape",fixed,axis,other,start,seq))
                for i,(l,x,z) in enumerate(zip(seq,seq[1:],seq[2:]), start+1):
                    triples += 1
                    pt = (i,other) if axis == 0 else (other,i)
                    cancellation += negterms.get(pt,0) >= 2
                    if x*x < l*z:
                        failures.append(("LC",fixed,axis,other,i,(l,x,z)))
                    if l*z and (best is None or x*x*best.denominator < l*z*best.numerator):
                        best = Fraction(x*x,l*z)
                        scale = gcd(*seq)
                        witness = (fixed,"L" if axis == 0 else "R",other,start,i,
                                   scale,[e//scale for e in seq],negterms.get(pt,0))
    print("powers",powers,"distinct layers",len(layers),"nonzero coefficients",nz,
          "L/R rows",rows,"interior triples",triples,"centers with >=2 negative summands",
          cancellation,"min ratio",best,"failures",len(failures),flush=True)
    print("witness: ((x2,x3,y,x7,x8,x9 exps),axis,other exp,start,mid,scale,primitive row,negative terms)",
          witness,flush=True)
    if failures:
        print("first failure",failures[0],flush=True)

for m in (2,4,8,16):
    for family in (0,1):
        experiment(m,family)
```
