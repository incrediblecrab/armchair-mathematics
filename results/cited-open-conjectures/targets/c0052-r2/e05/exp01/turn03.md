```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as F
from itertools import permutations
from math import comb, gcd, isfinite
import numpy as np
import sympy as S

v = S.Symbol("v")
inf = float("inf")

@cache
def cycle(d,k):
    h = comb(d-k-1,k-1) if k else 0
    return comb(d-k,k)+h, h

@cache
def step(l,r):
    x,y,z = l
    out = []
    for a in range(min(r,(r+x)//2)+1):
        A,U = cycle(r+x,a)
        for b in range(max(0,r-a-(r+z)//2), min(r-a,(r+y)//2)+1):
            c = r-a-b
            B,V = cycle(r+y,b)
            C,W = cycle(r+z,c)
            w,rem = divmod(x*U*B*C+y*A*V*C+z*A*B*W,r)
            assert rem == 0
            if w:
                out.append(((x+r-2*a,y+r-2*b,z+r-2*c),w))
    return out

@cache
def prefix(p):
    if not p:
        return {(1,0,0):1}
    f = Counter()
    for l,w in prefix(p[:-1]).items():
        for e,k in step(l,p[-1]):
            f[e] += w*k
    return f

def grouped(p,r):
    n = (sum(p)+r)//2
    table = defaultdict(dict)
    for l,w in prefix(p).items():
        for (x,y,z),k in step(l,r):
            i,j = x//2,y//2
            d = n-i
            assert j+z//2 == d
            g = table[i].setdefault(l[0],[0]*(d+1))
            g[j] += w*k
    return table

def gamma(row):
    d = len(row)-1
    assert row == row[::-1]
    g = []
    for k in range(d//2+1):
        g.append(row[k]-sum(c*comb(d-2*j,k-j) for j,c in enumerate(g)))
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def primitive(g):
    h = gcd(*g)
    return tuple(c//h for c in g)

def poly(g):
    return S.Poly.from_list(g[::-1],v,domain=S.ZZ)

def eval_at_minus(g,q):
    a,b = -q.numerator,q.denominator
    h, power = g[-1], 1
    for c in g[-2::-1]:
        power *= b
        h = a*h+c*power
    return h

@cache
def rootboxes(g):
    # Boxes are in increasing order of w=-v. Floating point only proposes
    # their endpoints. Disjoint exact sign changes must exhaust the degree.
    e = next(i for i,c in enumerate(g) if c)
    h = g[e:]
    zero = [(F(0),F(0))]*e
    if len(h) == 1:
        return tuple(zero)
    scale = max(map(abs,h))
    rr = np.roots([c/scale for c in h[::-1]])
    if all(isfinite(a.real) and a.real < 0 and abs(a.imag) < -1e-8*a.real for a in rr):
        boxes = []
        for u in sorted(-a.real for a in rr):
            a,b = F(float(u*(1-2e-7))),F(float(u*(1+2e-7)))
            if a <= 0 or (boxes and boxes[-1][1] >= a) or eval_at_minus(h,a)*eval_at_minus(h,b) >= 0:
                break
            boxes.append((a,b))
        if len(boxes) == len(h)-1:
            return tuple(zero+boxes)
    exact = poly(h).intervals(eps=S.Rational(1,10**18))
    boxes = []
    for (a,b),m in reversed(exact):
        if b >= 0:
            if b > 0 or a == 0:
                return None
        boxes.extend([(F(-b),F(-a))]*m)
    return tuple(zero+boxes) if len(boxes) == len(h)-1 else None

def common(gs):
    keys = list(gs)
    bs = {x:rootboxes(primitive(gs[x])) for x in keys}
    if any(b is None for b in bs.values()):
        return "bad group", next(x for x in keys if bs[x] is None)
    D = max(map(len,bs.values()))
    if D < 2:
        return "common", ()
    def check(bs):
        bs = {x:list(b)+[(inf,inf)]*(D-len(b)) for x,b in bs.items()}
        for k in range(D-1):
            x = max(keys,key=lambda x: bs[x][k][0])
            y = min(keys,key=lambda x: bs[x][k+1][1])
            a,b = bs[x][k][0],bs[y][k+1][1]
            if a > b or a == inf:
                return "no common", (k,x,y)
            if max(bs[x][k][1] for x in keys) > min(bs[x][k+1][0] for x in keys):
                return "refine", ()
        return "common", ()
    status,wit = check(bs)
    if status != "refine":
        return status,wit
    # Resolve coincident or very close roots by exact joint rank isolation.
    iso = S.polys.polytools.intervals([poly(primitive(gs[x])) for x in keys])
    ranks = {x:[] for x in keys}
    for rank,(iv,ms) in enumerate(reversed(iso)):
        for j,m in ms.items():
            ranks[keys[j]].extend([(rank,rank)]*m)
    return check(ranks)

def sturm(P):
    q = poly(P).sqf_part()
    chain = q.sturm()
    def V(seq):
        s = [S.sign(c) for c in seq if c]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return q.degree(), (V([f.LC()*(-1)**f.degree() for f in chain]),
                        V([f.eval(0) for f in chain]),V([f.LC() for f in chain]))

spec = [((1,3,9),(12,23,41)), ((2,5,11),(16,27,42)), ((1,4,8,15),(19,31))]
tot = Counter()
examples = {}
switches = defaultdict(dict)

for parts, finals in spec:
    for r in finals:
        local = Counter()
        for p in permutations(parts):
            local["profiles"] += 1
            for i,raw in sorted(grouped(p,r).items()):
                P = tuple(map(sum,zip(*raw.values())))
                gs = {x:gamma(row) for x,row in raw.items()}
                G = gamma(P)
                boxes = rootboxes(primitive(G))
                if boxes is None:
                    deg,vs = sturm(P)
                    print("Exceptional actual sum:",p+(r,),i,P,deg,vs,flush=True)
                    if vs[0]-vs[2] < deg:
                        raise SystemExit
                else:
                    local["actual rows certified"] += 1
                    local["actual roots with multiplicity"] += len(P)-1-next(j for j,c in enumerate(P) if c)
                status,wit = common(gs)
                local[status] += 1
                switches[parts,r,i][p] = status
                D = max(map(len,gs.values()))
                pos = {x:g for x,g in gs.items() if g[0]>0 and len(g)==D}
                if len(pos)>=2 and D>=3:
                    local["endpoint-free tests"] += 1
                    st,ww = common(pos)
                    local["endpoint-free "+st] += 1
                    if st == "no common":
                        k,x,y = ww
                        score = (D,sum(parts)+r,p,i)
                        if "endpoint-free" not in examples or score < examples["endpoint-free"][0]:
                            examples["endpoint-free"] = (score,p+(r,),i,k,x,gs[x],y,gs[y],P)
                if status == "bad group":
                    item = (len(gs[wit]),sum(parts)+r,p+(r,),i,wit,gs[wit],P)
                    if "bad" not in examples or item < examples["bad"]:
                        examples["bad"] = item
        tot.update(local)
        print("prefix permutations",parts,"fixed final",r,dict(local),flush=True)

print("TOTAL",dict(tot))
for key, data in examples.items():
    print("witness",key,data,"actual Sturm",sturm(data[-1]))
    if key == "endpoint-free":
        _,p,i,k,x,g,y,h,P = data
        B,C = rootboxes(primitive(g)),rootboxes(primitive(h))
        lower,upper = C[k+1][1],B[k][0]
        if lower < upper:
            q = F(0)
            for m in range(100):
                q = F((lower*(2**m))//1+1,2**m)
                if lower < q < upper:
                    break
            print("Exact cut w=-v =",q, "numbers of roots in (-q,0) for the two groups:",
                  poly(g).count_roots(-q,0),poly(h).count_roots(-q,0))
changed = [(key,vals) for key,vals in switches.items() if len(set(vals.values()))>1]
print("Fixed (prefix multiset,r,i) whose common-interlacer status changes with prefix order:",len(changed))
for key,vals in changed[:3]:
    print(key,{s:next(p for p in vals if vals[p]==s) for s in sorted(set(vals.values()))})
```
