```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, prod
from fractions import Fraction
import sympy as sp

# A flat type describes the restriction to that flat:
# B(t): Boolean; L(b,a,s): b doubled leaves on one hub line,
# a hub column on that line (0 or 1), and s singleton coloops;
# P(a,p): both hub dimensions spanned, with gain multiplicities p.
def B(t): return ("B", t)
def L(b, a, s): return ("L", b, a, s)
def P(a, p): return ("P", a, tuple(sorted(i for i in p if i)))

def rank(K):
    if K[0] == "B": return K[1]
    if K[0] == "L": return 1 + K[1] + K[3]
    return 2 + sum(K[2])

@cache
def proper(K):
    out = Counter()
    if K[0] == "B":
        n = K[1]
        for t in range(n):
            out[B(t)] = comb(n, t)
    elif K[0] == "L":
        _, b, a, s = K
        for i, j in product(range(b+1), range(s+1)):
            w = comb(b,i)*comb(s,j)
            out[B(i+j)] += w * 2**i
            if (a or i) and (i,j) != (b,s):
                out[L(i,a,j)] += w
    else:
        _, a, p = K
        n, m = sum(p), 2+a
        # The intersection D of the column span with the hub plane is zero.
        for t in range(n+1):
            out[B(t)] = comb(n,t)*m**t
        # D is a line. Each tuple gives (number of eligible leaves, hub column).
        # Eligible leaves have one pair of sites equal modulo D.
        for b, axis in [(i,0) for i in p] + [(n,1)]*(2*a):
            for i in range(0 if axis else 1, b+1):
                for j, k in product(range(b-i+1), range(n-b+1)):
                    w = (comb(b,i)*comb(b-i,j)*(m-2)**j
                         * comb(n-b,k)*m**k)
                    if w:
                        out[L(i,axis,j+k)] += w
        # D is the plane: every touched leaf is full.
        for q in product(*(range(v+1) for v in p)):
            if q != p and (a or sum(i > 0 for i in q) >= 2):
                out[P(a,q)] += prod(comb(v,i) for v,i in zip(p,q))
    assert all(rank(W) < rank(K) and w > 0 for W,w in out.items())
    return out

@cache
def polynomials(K):
    # Propositions 4.6-4.7, applied at the last proper flat.
    # Each flat W contributes sign*[d+1]_x*F_W to F_K,
    # and sign*[d]_x*F_W to H_K, where d is the rank gap.
    r = rank(K)
    if r == 0:
        return (1,), (1,)
    F, H = [0]*(r+1), [0]*r
    for W, w in proper(K).items():
        d = r-rank(W)
        signw = w if d%2 else -w
        for i, c in enumerate(polynomials(W)[0]):
            v = signw*c
            for j in range(i,i+d):
                F[j] += v
                H[j] += v
            F[i+d] += v
    assert F == F[::-1] and H == H[::-1]
    return tuple(F), tuple(H)

def gamma(H):
    n = len(H)-1
    rem = list(H)
    g = []
    for i in range(n//2+1):
        v = rem[i]
        g.append(v)
        for j in range(n-2*i+1):
            rem[i+j] -= v*comb(n-2*i,j)
    assert not any(rem)
    while g and not g[-1]: g.pop()
    return tuple(g)

def partitions(n, lo=1):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for p in partitions(n-i,i):
            yield (i,)+p

y = sp.Symbol("y")
def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    poly = sp.Poly.from_list(list(reversed(g)), y, domain=sp.QQ)
    sq = poly.sqf_part()
    seq = sq.sturm()
    vm = variations([sp.sign(v.LC())*(-1)**v.degree() for v in seq])
    vz = variations([sp.sign(v.eval(0)) for v in seq])
    vp = variations([sp.sign(v.LC()) for v in seq])
    return sq.degree(), vm, vz, vp

def scaled_eval(g,t):
    # Denominator-cleared evaluation at -t.
    a,b = t.as_integer_ratio()
    return sum(c*(-a)**i*b**(len(g)-1-i) for i,c in enumerate(g))

def separators(gs):
    d = len(gs[0])-1
    if not all(len(g)==d+1 and g[0]>0 and g[-1]>0 for g in gs):
        return None
    for subdivisions in (1,4,16):
        probes = sorted({Fraction(2)**e*Fraction(subdivisions+i,subdivisions)
                         for e in range(-32,12) for i in range(subdivisions)})
        picked = []
        for t in probes:
            if len(picked)==d-1: break
            wanted = (-1)**(len(picked)+1)
            if all(wanted*scaled_eval(g,t)>0 for g in gs):
                picked.append(-t)
        if len(picked)==d-1:
            return ",".join(str(t) for t in picked)
    return None

groups = defaultdict(list)
bad = []
for a in (0,1):
    for n in range(7,10 if a else 13):
        counts = Counter()
        for p in partitions(n):
            h = len(p)
            if not a and h not in (3,4): continue
            H = polynomials(P(a,p))[1]
            g = gamma(H)
            check = ((h+1)*3**n-sum(2**i*3**(n-i) for i in p) if a
                     else 1+(h-1)*2**n-sum(2**(n-i) for i in p))
            assert H[0] == g[0] == check, (a,p,H,check)
            sd,vm,vz,vp = sturm(g)
            counts[(len(g)-1,sd,vm,vz,vp)] += 1
            if vm-vz != sd or g[0]<=0:
                bad.append((a,p,H,g,(sd,vm,vz,vp)))
            groups[a,n].append(g)
            if (a,p) in [(0,(1,2,4)),(0,(3,3,3,3)),(1,(1,2,4)),(1,(1,)*9)]:
                print("EXAMPLE anchors,partition,gamma,H:",a,p,g,H,flush=True)
        print("GROUP anchors,n:",a,n,"(degree,sqf_degree,V-,V0,V+):count",
              dict(counts),"common negative gamma probes:",
              separators(groups[a,n]),flush=True)
print("TOTAL",sum(map(len,groups.values())),"DEFICITS",bad,flush=True)
for n in (7,8,9):
    print("BOTH anchor choices, n:",n,"common probes:",
          separators(groups[0,n]+groups[1,n]),flush=True)
```
