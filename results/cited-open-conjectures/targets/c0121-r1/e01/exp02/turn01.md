```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, prod
from fractions import Fraction

T = ((0,2),(2,4),(0,4),(0,5),(5,7),(7,9),(5,9))
targets = ((1,9),(2,8),(3,7),(4,6))
others = T[:3] + T[4:]
# Balanced base 32: bridge exponent first, then the six fixed exponents.
unit = {edge: 32**i for i,edge in enumerate(((0,5),) + others)}
one = {0: 1}

def unpack(k, n):
    out = []
    for _ in range(n):
        k, r = divmod(k + 16, 32)
        out.append(r - 16)
    assert k == 0
    return tuple(out)

def mul(A, B):
    C = defaultdict(int)
    for i, a in A.items():
        for j, b in B.items():
            C[i+j] += a*b
    return dict(C)

def arc(i, j):
    return p(*sorted((i,j)))

@cache
def p(i, j):
    if (i,j) in unit:
        return {unit[i,j]: 1}
    if j == i+1 or (i,j) == (0,9):
        return one
    k,l = next((k,l) for k,l in T if i<k<j<l or k<i<l<j)
    C = Counter(mul(arc(i,k), arc(j,l)))
    C.update(mul(arc(i,l), arc(j,k)))
    return {e-unit[k,l]: v for e,v in C.items()}

bridge = []
for i,j in targets:
    A = mul(arc(0,i), arc(5,j))
    B = mul(arc(i,5), arc(0,j))
    A,B = ({e-1:v for e,v in P.items()} for P in (A,B))
    assert Counter(A) + Counter(B) == p(i,j)
    assert all(max(map(abs,unpack(e,7))) <= 1 for e in A.keys() | B.keys())
    bridge.append((A,B))
masses = [sum(A.values())+sum(B.values()) for A,B in bridge]
print("single-diagonal coefficient sums:", masses)

@cache
def power(i, side, n):
    return mul(power(i,side,n-1), bridge[i][side]) if n else one

@cache
def split_power(i, n, k):
    P = mul(power(i,0,k), power(i,1,n-k))
    return {e:comb(n,k)*v for e,v in P.items()}

def profiles(layers, key, lo, row):
    out = {}
    for split, P in layers.items():
        vals = tuple(P.get(32*key+q,0) for q in range(lo,lo+len(row)))
        if any(vals):
            out[split] = vals
    assert tuple(map(sum,zip(*out.values()))) == row
    return out

stats = defaultdict(Counter)
closest = {}
first_bad = {}
diagnostic = None
for powers in sorted((v for v in product(range(1,5), repeat=4) if sum(v)<=7),
                     key=lambda v:(sum(v),v)):
    n = sum(powers)
    S = stats[n]
    S["products"] += 1
    layers = {}
    total = Counter()
    for split in product(*(range(v+1) for v in powers)):
        parts = [split_power(i,v,k) for i,(v,k) in enumerate(zip(powers,split))]
        P = one
        for part in sorted(parts,key=len):
            P = mul(P,part)
        layers[split] = P
        total.update(P)
    assert sum(total.values()) == prod(m**v for m,v in zip(masses,powers))
    rows = defaultdict(dict)
    for e,v in total.items():
        key,r = divmod(e+16,32)
        rows[key][r-16] = v
    S["nonzero_bridge_slices"] += len(rows)
    S["Laurent_terms"] += len(total)
    for key, vals in rows.items():
        k = unpack(key,6)
        assert sum(k[:3])-sum(k[3:]) == sum(t*v for t,v in zip((-1,1,-1,1),powers))
        lo,hi = min(vals),max(vals)
        row = tuple(vals.get(q,0) for q in range(lo,hi+1))
        S["nonsingleton"] += hi>lo
        S["max_width"] = max(S["max_width"],len(row))
        S["gapped"] += 0 in row
        mode = row.index(max(row))
        nonuni = (any(row[t]>row[t+1] for t in range(mode)) or
                  any(row[t]<row[t+1] for t in range(mode,len(row)-1)))
        S["nonunimodal"] += nonuni
        if nonuni and "unimodality" not in first_bad:
            valley = next((lo+s,lo+q,lo+t) for q in range(1,len(row)-1)
                          for s in range(q) for t in range(q+1,len(row))
                          if row[q]<min(row[s],row[t]))
            first_bad["unimodality"] = (powers,k,lo,row,valley,profiles(layers,key,lo,row))
        for t in range(1,len(row)-1):
            L,C,R = row[t-1:t+2]
            if C*C < L*R:
                S["failed_LC_inequalities"] += 1
                if "log-concavity" not in first_bad:
                    first_bad["log-concavity"] = (powers,k,lo,row,lo+t,profiles(layers,key,lo,row))
            if L*R:
                S["positive_neighbor_tests"] += 1
                if n not in closest or C*C*closest[n][1] < L*R*closest[n][0]:
                    closest[n] = (C*C,L*R,powers,k,lo+t,(L,C,R))
        if n == 4 and len(row)>=3:
            layers_here = profiles(layers,key,lo,row)
            peaks = [v.index(max(v)) for v in layers_here.values() if v.count(max(v))==1]
            if len(set(peaks))>=2:
                score = (max(peaks)-min(peaks),-len(layers_here))
                if diagnostic is None or score>diagnostic[0]:
                    diagnostic = (score,powers,k,lo,row,layers_here)
assert sum(S["products"] for S in stats.values()) == 35
for n,S in sorted(stats.items()):
    print("degree",n,dict(S),"LC failures",S["failed_LC_inequalities"])
    if n in closest:
        num,den,*witness = closest[n]
        print("  smallest C^2/(L*R):",Fraction(num,den),"(powers,key,q,triple):",witness)
print("different resolution peaks (score,powers,key,first q,row,layers):",diagnostic)
print("first failures:",first_bad)
```
