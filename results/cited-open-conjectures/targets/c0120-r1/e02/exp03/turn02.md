```python
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import comb
import sympy as S

# Can the negative cross terms at fixed j+J be absorbed by nearer columns?
# If so, the same finite calculation covers every k, not just 2, 4, 8.
a,b,c,e,x,s = V = S.symbols("a b c e x s")  # x=p47
p14, p03, p46 = (b+c)/a, (a+c)/b, (1+x)/e
p06, p05 = (c+s*p46)/x, (c*e+s)/x
F = [(p46+p06*p14)/c, (p03*p46+p06)/c, (p03+p05)/c]

def terms(f):
    out = {}
    for term in S.Add.make_args(S.expand(f)):
        coeff, mon = term.as_coeff_Mul()
        exp = tuple(int(mon.as_powers_dict()[v]) for v in V)
        assert coeff > 0 and term == coeff*S.prod(v**i for v,i in zip(V,exp))
        out[exp] = int(coeff)
    return out

F = [terms(f) for f in F]
assert [sum(f.values()) for f in F] == [8,7,4]

def mul(P,F):
    out = defaultdict(int)
    for (a,b,c,e,q,j), z in P.items():
        for (A,B,C,E,Q,J), w in F.items():
            out[a+A,b+B,c+C,e+E,q+Q,j+J] += z*w
    return out

count, first = Counter(), {}
def check(P,powers):
    count["products"] += 1
    assert sum(P.values()) == 8**powers[0]*7**powers[1]*4**powers[2]
    groups = defaultdict(lambda: defaultdict(dict))
    for (a,b,c,e,q,j),v in P.items():
        groups[a,b,c,e][j][q] = v
    for key, cols in groups.items():
        count["keys"] += 1
        js = sorted(cols)
        lo = min(min(A) for A in cols.values())
        hi = max(max(A) for A in cols.values())
        masks = {j:sum(1 << (q-lo) for q in A) for j,A in cols.items()}
        for p in range(len(js)):
            mask = 0
            for j in js[p:]:
                mask |= masks[j]
                normalized = mask // (mask & -mask)
                count["column blocks"] += 1
                if normalized & (normalized+1):
                    count["gapped block unions"] += 1
                    first.setdefault("gap",(powers,key,js[p],j,lo,mask))
        for q in range(lo+1,hi):
            triple = {j:tuple(A.get(z,0) for z in (q-1,q,q+1)) for j,A in cols.items()}
            # Pair kernel weights W_j W_J at fixed j+J, from center outward.
            bysum = defaultdict(list)
            for j,J in combinations_with_replacement(js,2):
                l,m,r = triple[j]
                L,M,R = triple[J]
                delta = (m*m-l*r) if j==J else (2*m*M-l*R-L*r)
                bysum[j+J].append((J-j,j,J,delta))
                if delta<0:
                    count["negative individual pair terms"] += 1
                # Independently test the paper's discrete midpoint bound.
                floor,ceil = (j+J)//2,(j+J+1)//2
                mid = cols.get(floor,{}).get(q,0)*cols.get(ceil,{}).get(q,0)
                for side in ((l*R,) if j==J else (l*R,L*r)):
                    if side:
                        count["positive midpoint comparisons"] += 1
                        if mid<side:
                            count["failed midpoint comparisons"] += 1
                            first.setdefault("midpoint",(powers,key,q,j,J,side,mid))
            for total,items in bysum.items():
                cumulative = 0
                for radius,j,J,delta in sorted(items):
                    cumulative += delta
                    count["pair prefixes"] += 1
                    if cumulative<0:
                        count["negative pair prefixes"] += 1
                        first.setdefault("prefix",(powers,key,q,total,radius,sorted(items)))
            if (powers,key,q)==((2,1,1),(-2,0,-2,-3),-3):
                print("First negative example: column triples",sorted(triple.items()))
                print("Center-outward terms at j+J=6:",sorted(bysum[6]))
                for k,ell in [(2,6)]:
                    weighted = tuple(sum(
                        comb(2*k,k)*comb(k,ell-k-j)**2*T[z]
                        for j,T in triple.items() if 0<=ell-k-j<=k)
                        for z in range(3))
                    print("Full triple at k,ell =",k,ell,weighted)

R = {(0,)*6:1}
for r in range(1,6):
    R = mul(R,F[0])
    T = R
    for t in range(1,7-r):
        T = mul(T,F[1])
        H = T
        for h in range(1,8-r-t):
            H = mul(H,F[2])
            check(H,(r,t,h))

assert count["products"] == 35
print("Counts:",dict(count))
print("First obstructions to sufficient tests:",first)
```
