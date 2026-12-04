```python
from math import comb
from collections import Counter, defaultdict
from itertools import groupby
import sympy as S

def a(k):
    if k <= 5:
        return k
    return (3 * 2**(k//2 - 1) if k % 2 == 0 else 2**(k//2 + 1)) - 2

def c_exact(k, m):
    assert m >= a(k)
    if k == 3:
        return (m + 1)//2
    if k == 4:
        return (m - 3*(m % 2))//2
    if k == 5:
        return (m + 4)//6
    return m//a(k)

# Certify bounds for all t before choosing the finite loop limits.
T, C = S.symbols("T C", integer=True)
endpoint_slack = T*(T+2) - 2*C - (T-2)*(2*T+1)
assert S.expand(endpoint_slack - (8-2*C-(T-2)*(T-3))) == 0
ordinary_slack = T*(T+1) - 2*C - (T-2)*(T+3)
assert S.expand(ordinary_slack - (6-2*C)) == 0
print("Endpoint: (t-2)(t-3) <= 8-2c <= 6; t <= 5.")
print("Nonendpoint: (t-2)(d-t-3) <= 6-2c <= 4; t>=7 gives d<=t+3.")

# m>k and nonnegative outsider slack imply d>=t+k-2, since c>=1.
# Thus k>=6 is impossible in the nonendpoint tail. For k=3,4,5,
# j=d-t has the following exhaustive range. On t=7+i+6u each
# slack is affine in u: m=2t+j+1 increases by 12 each step.
tail = defaultdict(list)
for k in (3, 4, 5):
    for j in range(k-2, 4):
        for i in range(6):
            t0 = 7+i
            m0 = 2*t0+j+1
            c0 = c_exact(k, m0)
            dc = 2 if k == 5 else 6
            assert c_exact(k, m0+12) == c0+dc
            # Slacks at u=0 and their exact slopes. A valid tuple
            # requires BOTH slacks nonnegative at the same u>=0.
            out = ((j-k+2)*(m0-k)-2*(c0-1), 12*(j-k+2)-2*dc)
            root = ((3-j)*t0+2*j-2*c0, 6*(3-j)-2*dc)
            for name, (intercept, slope) in (("outsider", out), ("root", root)):
                if intercept < 0 and slope <= 0:
                    tail[k,j,name].append((intercept,slope))
                    break
            else:
                raise AssertionError((k,j,i,out,root))
for key, cert in sorted(tail.items()):
    print("tail (k,d-t,failed test)", key, "residues", len(cert),
          "max intercept, max slope", tuple(map(max, zip(*cert))))

ledger = {
    5: {(11,7),(12,8),(13,8)},
    6: {(13,8),(14,9),(15,9),(15,10),(16,11),(17,10),(17,11)},
    7: {(14,9),(15,10),(16,11),(17,11)},
}
def exclusion(k,m,t,d,R):
    if (k,m,t,d) == (6,11,3,7):
        return "spanning-chords repair at outsider"
    if (m,d) in ledger.get(k,set()):
        return "exchange ledger"
    if t == 3 and d >= 8:
        return "three-cover score" if R <= 5 else "maximum-column screen"
    return "UNMATCHED"

def intervals(values):
    out = []
    for _, g in groupby(enumerate(sorted(values)), lambda iv: iv[1]-iv[0]):
        v = [x for _,x in g]
        out.append(str(v[0]) if len(v)==1 else f"{v[0]}..{v[-1]}")
    return ",".join(out)

rows = defaultdict(list)
spanning = set()
miss = []
totals = Counter()
for t in range(3,7):
    ordinary_cap = t+3+4//(t-2)
    endpoint_cap = (t*(t+2)-2)//(t-2) if (t-2)*(t-3)<=6 else 0
    dcap = max(ordinary_cap,endpoint_cap)
    assert dcap <= 13
    print("t,ordinary d cap,endpoint d cap (0=impossible):",t,ordinary_cap,endpoint_cap)
    for d in range(1,dcap+1):
        m = d+t+1
        for k in range(3,m+1):
            if a(k)>m:
                continue
            if m==k:
                spanning.add((k,m,t,d))
                continue
            c = c_exact(k,m)
            D = comb(m-1,2)+c
            lam = (m-k)*d+comb(k-1,2)+1-D
            assert 2*lam == (m-k)*(d-t-k+2)-2*(c-1)
            if lam<0:
                continue
            # Conservative: no realizability assumptions about J beyond
            # these logged scalar bounds on its maximum degree.
            for R in range(min(d,2*t+1)+1):
                if (t-2)*d > t*max(R,2*t)-t*(t-1)-2*c:
                    continue
                if R==2*t+1 and 2*c>t-1:
                    continue
                reason = exclusion(k,m,t,d,R)
                rows[k,m,t,d,D,reason].append(R)
                totals[reason] += 1
                if reason=="UNMATCHED":
                    miss.append((k,m,t,d,R,D))
print("m=k before root tests (spanning repair forces original isolates):",sorted(spanning))
for (k,m,t,d,D,reason), Rs in sorted(rows.items()):
    print((k,m,t,d), "D* =",D,"R =",intervals(Rs),"=>",reason)
print("totals by disjoint first applicable exclusion:",sorted(totals.items()))
print("distinct (k,m,t,d):",len({key[:4] for key in rows}),"unmatched tuples:",miss)
```
