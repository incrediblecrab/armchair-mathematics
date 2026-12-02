```python
from itertools import combinations_with_replacement
from math import comb, gcd
from operator import mul
from fractions import Fraction
from time import monotonic

deadline = monotonic() + 85

class BudgetReached(Exception):
    pass

def check_time():
    if monotonic() >= deadline:
        raise BudgetReached

def certify(r, c):
    h, d = r-1, (r-1)//2
    assert c <= h < 2*c
    bc = [[comb(i,j) for j in range(i+1)] for i in range(4*c+1)]
    def C(n,j):
        return bc[n][j] if 0 <= j <= n else 0
    def sign(i):
        return -1 if i & 1 else 1

    # Evaluate gamma polynomials at K using integer arithmetic throughout.
    # On the Newton interpolation grid, n_total < 8c. By the EL-labeling
    # and Thm 4.9 each gamma coefficient counts at most (8c)^r flags.
    # A mixed forward difference amplifies that bound by at most 2^(4c).
    bits = r*(8*c).bit_length() + 4*c + 2
    K = 1 << bits
    mask, half = K-1, K//2
    def unpack(v):
        p = []
        for _ in range(d+1):
            a = ((v+half) & mask)-half
            p.append(a)
            v = (v-a) >> bits
        assert v == 0
        return tuple(p)

    # J[l] is the gamma evaluation of 1+x+...+x^l.
    J = [1,1]
    for l in range(2,h+1):
        J.append(J[-1] - (J[-2] << bits))
    # F* for Boolean intervals, via 4.6.
    B, BJ = [], []
    for s in range(h+1):
        row = [B[z]*J[s-z] for z in range(s)]
        B.append(sum(sign(s-z+1)*C(s,z)*v for z,v in enumerate(row)) if s else 1)
        BJ.append(row+[B[-1]])

    # Newton coefficient e of F* for one full block plus u coloops.
    U, full = [], []
    for u in range(h-c+1):
        check_time()
        s = c+u
        row = []
        for e in range(c):
            v = 0
            for z in range(e,s):
                w = sum(C(c,j-e)*C(u,z-j)
                        for j in range(max(e,z-u), min(c-1,z)+1))
                v += sign(s-z+1)*w*BJ[s][z]
            v += sum(sign(u-l+1)*C(u,l)*J[u-l]*U[l][e] for l in range(u))
            row.append(v)
        U.append(row)
        full.append([sign(h-s)*v*J[h-s] for v in row])

    # In H*, a proper flat of rank s contributes
    # (-1)^(h-s) [h-s+1]_x F*_[0,flat], by eliminating F*_top in 4.6-4.7.
    W = [sign(h-s)*BJ[h][s] for s in range(h+1)]
    def uncoupled(b):
        base = [sum(C(b*c,s-E)*W[s] for s in range(E,h+1)) for E in range(h+1)]
        adj = []
        for e in range(c):
            check_time()
            row = []
            for other in range(h-c+1):
                v = 0
                for s in range(c+other,h+1):
                    # Remove Boolean choices using >=c elements of this block;
                    # insert its one full flat. Two violations cannot fit.
                    removed = sum(C(c,j-e)*C((b-1)*c,s-j-other)
                                  for j in range(c,min(c+e,s-other)+1))
                    v += C((b-1)*c,s-c-other)*full[s-c][e] - removed*W[s]
                row.append(v)
            adj.append(row)
        def value(es):
            E = sum(es)
            return base[E]+sum(adj[e][E-e] for e in es if E-e<=h-c)
        return value

    four, two = uncoupled(4), uncoupled(2)
    packed = set()
    for idx,es in enumerate(combinations_with_replacement(range(c),4)):
        if idx % 512 == 0:
            check_time()
        if sum(es)>h:
            continue
        p = four(es)
        support = sum(v!=0 for v in es)
        if support>2:
            packed.add(p)
        else:
            # Subtract each exceptional pair containing the support: at
            # rank h this removes old flats; below h its signed subtraction
            # supplies F* of the new exceptional hyperplane by Prop. 4.6.
            t = two(es[-2:])
            for m in ((5,), (2,3), (0,1))[support]:
                packed.add(p-m*t)
            if not support:
                base = unpack(p-5*t)
    packed.discard(0)
    rows = set()
    for v in packed:
        p = unpack(v)
        assert p[0]>0 and p[-1]>0
        q = gcd(*p)
        rows.add(tuple(a//q for a in p))
    known = {6:((457,15581,30162),14),7:((4970,356292,1627364,472582),21),
             20:(None,259)}
    if r in known:
        b,n = known[r]
        assert len(rows)==n and (b is None or base==b)

    for res in (2,8,32,128):
        nodes = []
        for exponent in range(-2*r, 2*r.bit_length()+2):
            check_time()
            for j in range(res,2*res):
                y = Fraction(-j,res)*Fraction(2)**exponent
                a,b = y.as_integer_ratio()
                sg = sign(len(nodes)+1)
                w = [sg*(a**i << ((b.bit_length()-1)*(d-i))) for i in range(d+1)]
                if sum(map(mul,base,w))<=0:
                    continue
                if all(sum(map(mul,p,w))>=0 for p in rows):
                    nodes.append(y)
                    if len(nodes)==d-1:
                        print("CERTIFIED rank",r,"cap",c,"all four sizes independently;",
                              len(rows),"primitive rows;",len(nodes),"separators",flush=True)
                        return nodes
    print("NO COMMON CERTIFICATE on this mesh, rank",r,flush=True)
    return None

last = None
for r,c in [(6,3),(7,4),(20,10)]+[(2*k,k) for k in range(11,33)]:
    try:
        nodes = certify(r,c)
    except BudgetReached:
        print("Time budget at rank",r,"not counted.",flush=True)
        break
    if nodes is None:
        break
    last = r,nodes
if last:
    print("Last full separator certificate, rank",last[0],":",
          ", ".join(map(str,last[1])),flush=True)
```
