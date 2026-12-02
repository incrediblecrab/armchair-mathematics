```python
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

D = 100  # Test every a,b >= 2 with degree a+2b <= D.
m = 2*D + 1
# A coefficient in a proper-flat sum is bounded by 2^m (2m)^(D+1):
# at most 2^m flats, and Theorem 4.9 bounds H_Q(1) by 2^rank times
# the number of maximal chains, which is at most m^rank.
W = (m + (D+1)*(2*m).bit_length() + 10)//8
B = 1 << (8*W)
dtype = np.dtype("V%d" % W)
bias = [0]
for _ in range(D+3):
    bias.append(bias[-1]*B + B//2)

def signed_H(V, r):
    # U_G=(-1)^r H*_G; V=sum_{nonempty flats F} U_{G/F}.
    # Props. 4.6-4.7 give U_G=x^r-sum_F [rk(F)+1]_x U_{G/F}
    # over nonempty flats. Hence (x-1)U_G = V - x^r V(1/x),
    # using symmetry for positive-rank quotients and U_top=1.
    raw = (V + bias[r+1]).to_bytes((r+1)*W, "little")
    rev = int.from_bytes(np.frombuffer(raw, dtype)[::-1].tobytes(), "little") - bias[r+1]
    u, rem = divmod(V-rev, B-1)
    assert rem == 0
    return u

def coeffs(u, d):
    raw = abs(u).to_bytes((d+1)*W, "little")
    return [int.from_bytes(raw[i:i+W], "little") for i in range(0,len(raw),W)]

def changes(h):
    d = len(h)-1
    if d % 2:
        g = [h[0]]
        for c in h[1:-1]:
            g.append(c-g[-1])
        assert g[-1] == h[-1]
    else:
        g = h
    target = d//2
    for mesh in (3,5,7):
        old = count = 0
        points = []
        for j in range(max(4,g[1].bit_length()-g[0].bit_length()+5)):
            e = j+mesh
            for k in range(1<<mesh, 1<<(mesh-1), -1):
                # Exact sign at -k/2^e, after clearing denominators.
                val, shift = g[-1], 0
                for c in reversed(g[:-1]):
                    shift += e
                    val = (c << shift) - k*val
                s = (val > 0) - (val < 0)
                if s and s != old:
                    count += int(old != 0)
                    points.append((-k,e))
                    old = s
                    if count == target:
                        return points
                    if count+1 == target and old < 0:
                        return points+[(0,0)]  # g(0)>0
    return None

def sturm(h):
    x = sp.Symbol("x")
    P = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ).sqf_part()
    A,C = P,P.diff()
    S = [A,C]
    while C.degree() > 0:
        T = -A.prem(C if C.LC() > 0 else -C)
        assert not T.is_zero
        A,C = C,T.primitive()[1]
        S.append(C)
    def variations(vals):
        sig = [v > 0 for v in vals if v]
        return sum(a != b for a,b in zip(sig,sig[1:]))
    return P,variations([f.LC()*(-1)**f.degree() for f in S]),variations([f.TC() for f in S])

def run():
    # M: merged terminals; E: distinct with a direct edge;
    # A: distinct without a direct edge. Each stores packed signed U.
    M,E,A,SM,SE,VM,VE = ({} for _ in range(7))
    ntest = simple = fallback = 0
    expected_sample = [32,2503,20733,39883,20733,2503,32]
    start = monotonic()
    for d in range(D+1):
        for q in range(d//2+1):
            p = d-2*q
            key = p,q
            sm = se = sa = vm = ve = um = ue = 0
            # Expand the flat-count substitutions in three triangular
            # stages: v -> v+3u, then constant shifts in v and u.
            for t in range(1,q+1):
                z = comb(q,t)
                w = z*3**t
                i = p+t,q-t
                sm += w*M[i]
                se += w*E[i]
                sa += w*A[i]
                j = p,q-t
                vm += z*SM[j]
                ve += w*SE[j]
            for t in range(1,p+1):
                z = comb(p,t)
                j = p-t,q
                um += z*VM[j]
                ue += (z<<t)*VE[j]

            # M substitutions: (1+u)^p (1+3u+v)^q.
            proper_m = sm+vm+um
            M[key] = signed_H(proper_m,d) if d else 1
            SM[key] = sm+M[key]
            VM[key] = vm+SM[key]

            # Distinct-to-distinct: (2+u)^p (3+3u+v)^q.
            # From E, merging forces contraction of its direct edge.
            proper_e = se+ve+ue + proper_m+M[key]
            E[key] = signed_H(proper_e,d+1)
            SE[key] = se+E[key]
            VE[key] = ve+SE[key]

            # From A, the u^p(3u+v)^q outcomes have no short path:
            # replace their E contribution by A, and exclude them from M.
            A[key] = signed_H(proper_e + sa-se-SM[key],d+1)
            if p < 2 or q < 2:
                continue

            h = coeffs(A[key], d)
            assert h[0] == 2**p * 3**q - 2**q
            assert h == h[::-1] and min(h) > 0
            pts = changes(h)
            ntest += 1
            if (p,q) == (2,2):
                assert h == expected_sample
                print("sample sign endpoints (numerator, denominator exponent):",pts,flush=True)
            if pts is None:
                fallback += 1
                P,v,w = sturm(h)
                if v-w < P.degree():
                    print("WITNESS a,b:",p,q,"H ascending:",h,
                          "square-free descending:",P.all_coeffs(),
                          "V(-infinity),V(0):",v,w,flush=True)
                    return
                simple += int(P.degree() == d)
            else:
                simple += 1
        if d in (30,50,70,85,100):
            print("degree <=",d,"tested",ntest,"simple and negative",simple,
                  "Sturm fallbacks",fallback,"seconds",round(monotonic()-start,1),flush=True)
    print("Complete:",ntest,"parameter pairs; extreme pairs:",(D-4,2),(2,(D-2)//2))
run()
```
