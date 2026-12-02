```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb
from fractions import Fraction
import sympy as S

edges = [(0,2),(2,4),(0,4),(4,7),(5,7),(0,7),(7,9),(7,10),(7,11)]
a,b,c,d,e,s,u,v,w = X = S.symbols("a b c d e s u v w")
seed = dict(zip(edges, X))
targets = [(1,6),(3,6),(3,5),(0,8)]

def crosses(E,F):
    i,j = E
    m,n = F
    return i<m<j<n or m<i<n<j

assert all(not crosses(E,F) for E,F in combinations(edges,2))
assert all(not crosses(E,F) for E,F in combinations(targets,2))

@cache
def p(i,j):
    if i>j:
        return p(j,i)
    if j-i==1 or (i,j)==(0,11):
        return S.Integer(1)
    if (i,j) in seed:
        return seed[i,j]
    m,n = next(E for E in edges if crosses((i,j),E))
    return S.expand((p(i,m)*p(j,n) + p(i,n)*p(j,m))/seed[m,n])

assert S.expand(p(0,8) - (s/u+s/(u*v)+s/(v*w)+1/w)) == 0
ks = (2,4,8)
weights = {}
for k in ks:
    direct = Counter()
    for A in range(2*k+1):
        for B in range(2*k-A+1):
            for C in range(2*k-A-B+1):
                D = 2*k-A-B-C
                if (A+B,B+C,C+D)==(k,k,k):
                    direct[A+B+C] += comb(2*k,A)*comb(2*k-A,B)*comb(2*k-A-B,C)
    weights[k] = [comb(2*k,k)*comb(k,i)**2 for i in range(k+1)]
    assert direct == {k+i:z for i,z in enumerate(weights[k])}

# Store exponents as (02,24,04,57,47,07), so the first four form the left key.
leftvars = (a,b,c,e,d,s)
def sparse(expr):
    out = {}
    for term in S.Add.make_args(S.expand(expr)):
        z, mon = term.as_coeff_Mul()
        powers = mon.as_powers_dict()
        ex = tuple(int(powers[x]) for x in leftvars)
        assert z.is_Integer and z>0 and term == z*S.prod(x**n for x,n in zip(leftvars,ex))
        out[ex] = out.get(ex,0) + int(z)
    return out

factors = [sparse(p(*E)) for E in targets[:3]]
print("Factor term counts and masses:", [(len(f),sum(f.values())) for f in factors])
def mul(P,F):
    out = defaultdict(int)
    for (x,y,z,E,q,j),v0 in P.items():
        for (X,Y,Z,G,Q,J),v1 in F.items():
            out[x+X,y+Y,z+Z,E+G,q+Q,j+J] += v0*v1
    return out

stats = {k:Counter() for k in ks}
best = {}
first_fail = {}
crossstats = Counter()
first_cross = None
products = 0

def update_best(label,num,den,witness):
    old = best.get(label)
    if old is None or num*old[1] < old[0]*den:
        best[label] = (num,den,witness)

def test(P,r,t,h):
    global products, first_cross
    products += 1
    power = (r,t,h)
    deg = sum(power)
    assert sum(P.values()) == S.prod(sum(f.values())**n for f,n in zip(factors,power))
    groups = defaultdict(lambda:defaultdict(dict))
    for (a0,b0,c0,e0,q,j),v0 in P.items():
        groups[a0,b0,c0,e0][j][q] = v0
    for key,cols in groups.items():
        lo = min(min(C) for C in cols.values())
        hi = max(max(C) for C in cols.values())
        n = hi-lo+1
        cols = {j:[C.get(q,0) for q in range(lo,hi+1)] for j,C in cols.items()}
        for C in cols.values():
            if any(y*y<x*z for x,y,z in zip(C,C[1:],C[2:])):
                crossstats["failing individual columns"] += 1
        neg = defaultdict(list)
        for j,J in combinations(sorted(cols),2):
            A,B = cols[j],cols[J]
            for m in range(1,n-1):
                delta = 2*A[m]*B[m]-A[m-1]*B[m+1]-B[m-1]*A[m+1]
                if delta<0:
                    crossstats["negative cross terms"] += 1
                    crossstats["distance",J-j] += 1
                    neg[m].append((j,J))
                    record = (deg,power,key,lo+m,j,J,A[m-1:m+2],B[m-1:m+2],delta)
                    if first_cross is None or record < first_cross:
                        first_cross = record
        for k in ks:
            rows = {}
            ncols = Counter()
            for j,C in cols.items():
                for i,weight in enumerate(weights[k]):
                    ell = j+k+i
                    if ell not in rows:
                        rows[ell] = [0]*n
                    R = rows[ell]
                    for m,val in enumerate(C):
                        R[m] += val*weight
                    ncols[ell] += 1
            st = stats[k]
            for ell,R in rows.items():
                st["slices"] += 1
                st["mixed slices"] += ncols[ell]>1
                l = next(m for m in range(n) if R[m])
                H = next(m for m in range(n-1,-1,-1) if R[m])
                row = R[l:H+1]
                gap = 0 in row
                mode = row.index(max(row))
                valley = (any(x>y for x,y in zip(row[:mode],row[1:mode+1])) or
                          any(x<y for x,y in zip(row[mode:],row[mode+1:])))
                st["gapped slices"] += gap
                st["nonunimodal slices"] += valley
                if gap or valley:
                    first_fail.setdefault("gap or valley",(power,k,key,ell,lo+l,row))
                for m in range(l+1,H):
                    x,y,z = R[m-1:m+2]
                    num,den = y*y,x*z
                    if num<den:
                        st["failed LC"] += 1
                        first_fail.setdefault("LC",(power,k,key,ell,lo+m,(x,y,z),lo+l,row))
                    if not den:
                        continue
                    st["positive-neighbor tests"] += 1
                    st["equalities"] += num==den
                    witness = (power,k,key,ell,lo+m,(x,y,z))
                    update_best((k,deg),num,den,witness)
                    update_best((k,"all"),num,den,witness)
                    if any(ell-2*k<=j<J<=ell-k for j,J in neg.get(m,())):
                        st["tests with active negative cross term"] += 1
                        update_best((k,"negative"),num,den,witness)

R = {(0,)*6:1}
for r in range(1,6):
    R = mul(R,factors[0])
    T = R
    for t in range(1,7-r):
        T = mul(T,factors[1])
        H = T
        for h in range(1,8-r-t):
            H = mul(H,factors[2])
            test(H,r,t,h)

assert products==35
print("Left products:", products, "full products:", products*len(ks))
print("Cross diagnostics:", dict(crossstats), "first example:", first_cross)
print("Failures:", first_fail)
for k in ks:
    print("k =",k,"statistics:",dict(stats[k]))
    print("Min ratios by left degree 3..7:",
          [str(Fraction(*best[k,D][:2])) if (k,D) in best else None for D in range(3,8)])
    for tag in ("all","negative"):
        if (k,tag) in best:
            N,D,W = best[k,tag]
            print("Min",tag,Fraction(N,D),"at (powers,k,left key,ell,q,triple):",W)
```
