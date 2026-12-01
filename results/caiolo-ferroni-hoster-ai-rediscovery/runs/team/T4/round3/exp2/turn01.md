```python
from itertools import product, groupby
from math import comb, factorial
from fractions import Fraction
from collections import defaultdict, Counter
import sympy as sp

x = sp.Symbol("x")

def flat_types(k, j):
    c = 2*k
    masks = [tuple(i for i in range(4) if not (s >> i) & 1) for s in range(16)]
    p = [(0, 2*k, 3*k, 4*k, 4*k)[s.bit_count()] + (j if s == 12 else 0)
         for s in range(16)]
    rk = {a: min(v + sum(a[i] for i in outside) for v, outside in zip(p, masks))
          for a in product(range(c+1), repeat=4)}
    flat = {a:r for a,r in rk.items()
            if all(a[i] == c or rk[a[:i]+(a[i]+1,)+a[i+1:]] == r+1
                   for i in range(4))}
    def canon(a):
        return tuple(sorted(a[:2]) + sorted(a[2:]))
    reps = sorted(set(map(canon, flat)), key=lambda a:(flat[a], a))
    index = {a:i for i,a in enumerate(reps)}
    return reps, [flat[a] for a in reps], {a:index[canon(a)] for a in flat}, len(flat)

def incidences(k, types, expanded):
    c = 2*k
    reps, ranks, ids, _ = types
    rows = []
    for bi,b in enumerate(reps):
        groups = defaultdict(int)
        for a in product(*(range(v+1) for v in b)):
            ai = ids.get(a)
            if ai is None or a == b:
                continue
            assert ranks[ai] < ranks[bi]
            mult, var = 1, []
            for h in range(4):
                if h in expanded and b[h] == c and a[h] < c:
                    var.append(a[h])
                else:
                    mult *= comb(b[h], a[h])
            u,v = sorted((var+[0,0])[:2])
            groups[ai,u,v] += mult
        rows.append([(ai, ranks[ai], u, v, m) for (ai,u,v),m in groups.items()])
    return rows

def dual_chow(k, z, ranks, rows):
    choose = [comb(2*k+z, a) for a in range(2*k)]
    F = [[1]]
    for s,row in zip(ranks[1:], rows[1:]):
        sums = [[0]*(p+1) for p in range(s)]
        for ai,p,u,v,m in row:
            w = m*choose[u]*choose[v]
            target = sums[p]
            for i,h in enumerate(F[ai]):
                target[i] += w*h
        diff = [0]*(s+2)
        for p,values in enumerate(sums):
            gap = s-p
            sign = 1 if gap % 2 else -1
            for i,h in enumerate(values):
                diff[i] += sign*h
                diff[i+gap+1] -= sign*h
        for i in range(1,s+1):
            diff[i] += diff[i-1]
        f = diff[:s+1]
        assert f == f[::-1]
        F.append(f)
    h = F[-1][:]
    for p,values in enumerate(sums):
        gap = s-p
        for i,v in enumerate(values):
            h[i+gap] += (-1)**gap*v
    assert h.pop() == 0 and h == h[::-1]
    n = len(h)-1
    g = []
    for i in range(n//2+1):
        g.append(h[i]-sum(v*comb(n-2*q, i-q) for q,v in enumerate(g)))
    return h,g

def sturm(h):
    A = sp.Poly.from_list(h[::-1], gens=x, domain=sp.ZZ)
    A = A.primitive()[1]
    B = A.diff().primitive()[1]
    seq = [A,B]
    while B.degree() > 0:
        R = -A.prem(B if B.LC() > 0 else -B)
        if R.is_zero:
            break
        A,B = B,R.primitive()[1]
        seq.append(B)
    def variations(vals):
        sig = [1 if a > 0 else -1 for a in vals if a != 0]
        return sum(a != b for a,b in zip(sig,sig[1:]))
    return (int(B.degree()), variations([q.LC()*(-1)**q.degree() for q in seq]),
            variations([q.TC() for q in seq]), variations([q.LC() for q in seq]))

def interpolate(gs, D):
    # P[e][i] = D! times [z^e t^i]G. A chain enters the whole state
    # at most once in each enlarged block, so degree <= 2*(2*k-1).
    P = [[0]*len(gs[0]) for _ in range(D+1)]
    falling = [1]
    vals = gs[:D+1]
    for s in range(D+1):
        for e,w in enumerate(falling):
            m = w*(factorial(D)//factorial(s))
            for i,g in enumerate(vals[0]):
                P[e][i] += m*g
        falling = [a-s*b for a,b in zip([0]+falling,falling+[0])]
        vals = [[b-a for a,b in zip(left,right)] for left,right in zip(vals,vals[1:])]
    for z,actual in enumerate(gs):
        assert [sum(row[i]*z**e for e,row in enumerate(P)) for i in range(len(actual))] == [
            factorial(D)*a for a in actual]
    while not any(P[-1]):
        P.pop()
    return P

def evalrow(row, a):
    # numerator of row(-a) with a positive common denominator
    n,d = a.numerator,a.denominator
    return sum(v*(-n)**i*d**(len(row)-1-i) for i,v in enumerate(row))

def certificate(Ps):
    d = len(Ps[0][0])-1
    if not all(P[0][0] > 0 and P[0][-1] > 0
               and all(row[0] >= 0 and row[-1] >= 0 for row in P) for P in Ps):
        return None
    grid = sorted({Fraction(2)**e*Fraction(m,4) for e in range(-24,13) for m in range(4,8)})
    def sign(a):
        vals = [[evalrow(row,a) for row in P] for P in Ps]
        if all(v[0]>0 and min(v)>=0 for v in vals):
            return 1
        if all(v[0]<0 and max(v)<=0 for v in vals):
            return -1
        return 0
    tagged = [(a,sign(a)) for a in grid]
    runs = [list(g) for _,g in groupby(((a,s) for a,s in tagged if s), key=lambda v:v[1])]
    if [g[0][1] for g in runs] != [(-1)**i for i in range(d+1)]:
        return None
    cuts = []
    for group in runs[1:-1]:
        dyadic = [a for a,s in group if a.numerator.bit_count()==1 and a.denominator.bit_count()==1]
        cuts.append(dyadic[len(dyadic)//2] if dyadic else group[len(group)//2][0])
    margins = []
    if all(row[0]>0 for P in Ps for row in P):
        for i,a in enumerate(cuts,1):
            margins.append(str(min(Fraction((-1)**i*evalrow(row,a), a.denominator**d*row[0])
                                   for P in Ps for row in P)))
        margins.append(str(min(Fraction(row[-1],row[0]) for P in Ps for row in P)))
    return list(map(str,cuts)),margins

for k in (2,3):
    allP = {}
    counts = Counter()
    D = 4*k-2
    for j in range(k+1):
        types = flat_types(k,j)
        print("flat vectors / symmetry types",k,j,types[-1],len(types[0]),flush=True)
        for label,expanded in (("CD",{2,3}),("AB",{0,1})):
            rows = incidences(k,types,expanded)
            gs = []
            for z in range(max(9,D+2)):
                h,g = dual_chow(k,z,types[1],rows)
                gs.append(g)
                if z <= 8:
                    ss = sturm(h)
                    counts[ss] += 1
                    if ss != (0,4*k-1,0,0):
                        print("inspect",k,j,label,z,"H ascending",h,"Sturm",ss,flush=True)
                if z == 8 and j == k:
                    print("max defect z=8",label,"H ascending",h,flush=True)
            P = interpolate(gs,D)
            allP[j,label] = P
            if label == "CD":
                print("G(z=0) ascending", gs[0],flush=True)
            print("ray",k,j,label,"degree z",len(P)-1,"G(z=8)",gs[8],flush=True)
    print("Sturm (gcd degree,V(-inf),V(0),V(+inf))",k,dict(counts),flush=True)
    shared = certificate(list(allP.values()))
    print("common |cuts|; minimum signed coefficient ratios incl. leading",k,shared,flush=True)
    if shared is None:
        for key,P in allP.items():
            print("individual certificate",k,key,certificate([P]),flush=True)
```
