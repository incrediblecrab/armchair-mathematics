```python
from functools import cache
from itertools import combinations
from collections import Counter
from math import comb, factorial
from fractions import Fraction
import time, signal
import numpy as np
import networkx as nx
import sympy as sp

start = time.monotonic()
R = 21
D = (R-1)//2
W = ((4*comb(R+1, 2))**R).bit_length()+4
G = 1 << W
L = W*(R+1)
X = 1 << L
MOD = (1 << (L*(D+1)))-1
t = sp.Symbol("t")

def graph(edges):
    m = 0
    for i,j in edges:
        if i > j:
            i,j = j,i
        m |= 1 << (j*(j-1)//2+i)
    return m

@cache
def adj(n,m):
    a = [0]*n
    for j in range(n):
        for i in range(j):
            if m >> (j*(j-1)//2+i) & 1:
                a[j] |= 1 << i
                a[i] |= 1 << j
    return tuple(a)

@cache
def canon(n,m):
    if not m or m == (1 << comb(n,2))-1:
        return m
    a = adj(n,m)
    def twin(i,j):
        return not ((a[i]^a[j]) & ~((1 << i)|(1 << j)))
    def search(cells):
        while True:
            masks = [sum(1 << v for v in cell) for cell in cells]
            nxt = []
            for cell in cells:
                bins = {}
                for v in cell:
                    key = tuple((a[v]&s).bit_count() for s in masks)
                    bins.setdefault(key, []).append(v)
                nxt.extend(bins[k] for k in sorted(bins))
            if len(nxt) == len(cells):
                break
            cells = nxt
        for p,cell in enumerate(cells):
            if all(twin(cell[0],v) for v in cell[1:]):
                continue
            reps = []
            for v in cell:
                if not any(twin(v,u) for u in reps):
                    reps.append(v)
            return min(search(cells[:p]+[[v],[u for u in cell if u != v]]+cells[p+1:])
                       for v in reps)
        order = sum(cells,[])
        return graph((i,j) for j in range(n) for i in range(j)
                     if a[order[j]] >> order[i] & 1)
    return search([list(range(n))])

@cache
def patterns(n):
    rows = [[] for _ in range(n+1)]
    powers = [[] for _ in rows]
    blocks = []
    def visit(i,e):
        if i == n:
            k = len(blocks)
            rows[k].append(tuple(blocks))
            powers[k].append(e)
            return
        visit(i+1,e)
        b = 1 << i
        for j in range(len(blocks)):
            blocks[j] ^= b
            visit(i+1,e+1)
            blocks[j] ^= b
        blocks.append(b)
        visit(i+1,e)
        blocks.pop()
    visit(0,0)
    return [(np.asarray(row,dtype=np.int16).reshape(len(row),k),
             np.array(powers[k],dtype=np.int64))
            for k,row in enumerate(rows)]

@cache
def pure(p,m):
    # Pure blocks on the arbitrary p-vertex side, with the other vertices
    # left unassigned; (i, Q, e) uses i+e vertices in i connected blocks.
    a = adj(p,m)
    nbr = [0]*(1 << p)
    conn = [False]*(1 << p)
    for s in range(1,1 << p):
        b = s & -s
        nbr[s] = nbr[s^b] | a[b.bit_length()-1]
        reach = b
        while reach != (v := reach | (nbr[reach]&s)):
            reach = v
        conn[s] = reach == s
    nbr = np.array(nbr,dtype=np.int16)
    conn = np.array(conn,dtype=bool)
    out = Counter()
    for i,(P,E) in enumerate(patterns(p)):
        sel = conn[P].all(axis=1)
        B,keys = P[sel],E[sel].copy()
        for j in range(1,i):
            N = nbr[B[:,j]]
            for h in range(j):
                keys += ((N & B[:,h]) != 0)*(1 << (4+j*(j-1)//2+h))
        vs,cs = np.unique(keys,return_counts=True)
        for v,c in zip(vs.tolist(),cs.tolist()):
            out[i,canon(i,v >> 4),v & 15] += c
    return tuple((i,q,e,w) for (i,q,e),w in out.items())

@cache
def S(n,k):
    if k < 0 or k > n:
        return 0
    if n == 0:
        return int(k == 0)
    return k*S(n-1,k)+S(n-1,k-1)

@cache
def F(n,k,l):
    return sum((comb(n,h)*S(h,k)*(1+l*G)**(n-h)) << (W*(h-k))
               for h in range(k,n+1))

@cache
def mixed(v,u,c,h):
    z = 0
    for l in range(max(0,h-min(v,u)), min(c,h)+1):
        f = h-l
        z += (F(c,l,0)*factorial(f)*F(v,f,l)*F(u,f,l)) << (W*f)
    return z

@cache
def weights(p,b,c,i,v):
    n = p+b+c
    out = []
    for j in range(b+1):
        for h in range(c+min(v,b-j)+1):
            d = n-i-j-h
            if d <= 0:
                continue
            w = comb(b,j)*mixed(v,b-j,c,h)
            if w:
                out.append((j,h,d,w))
    return out

# State: a universal clique of size c joined to (Q joined to an
# independent b-set). Every mixed block becomes a universal vertex.
def contract_sum(p,b,c,i,q,v):
    z = 0
    for j,h,d,w in weights(p,b,c,i,v):
        a = H(i,q,j,h)*w
        diff = a if d >= D else a-(a << (L*(d+1)))
        z += diff if d%2 else -diff
    return z & MOD

shared_sum = cache(contract_sum)

@cache
def H(p,m,b,c):
    n = p+b+c
    if n == 0:
        return 1
    # Work mod X^(D+1), with g packed in each X digit. The expression
    # first accumulates (1-X)H, then inverts 1-X by a geometric series.
    z = ((1-X)*(-X)**n) & MOD if n <= D else 0
    for i,q,e,w in pure(p,m):
        f = contract_sum if i == p else shared_sum
        z += (w*f(p,b,c,i,q,p-i-e)) << (W*e)
    z &= MOD
    step = 1
    while step <= D:
        z = (z+(z << (step*L))) & MOD
        step *= 2
    return z

def gamma(p,m,b,c=0):
    n = p+b+c
    h = H(p,m,b,c)
    rows = []
    for i in range((n-1)//2+1):
        row = []
        for j in range(R+1):
            v = h & (G-1)
            if v >= G//2:
                v -= G
            h = (h-v) >> W
            if j < n:
                row.append(v)
            else:
                assert not v
        for k,r in enumerate(rows):
            w = comb(n-1-2*k,i-k)
            row = [a-w*b for a,b in zip(row,r)]
        rows.append(row)
    assert rows[0][0] == 1 and rows[0][1] == (m.bit_count()+p*b+c*(p+b)+comb(c,2))
    return rows

def at(rows,z):
    return [sum(v*z**j for j,v in enumerate(r)) for r in rows]

def sturm(cs):
    f = sp.Poly.from_list(cs[::-1],t,domain=sp.QQ).sqf_part()
    seq = f.sturm()
    def V(vs):
        signs = [z for z in vs if z]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (f.degree(), V([sp.sign(q.LC())*(-1)**q.degree() for q in seq]),
            V([sp.sign(q.TC()) for q in seq]), V([sp.sign(q.LC()) for q in seq]))

def shifted(cs,s):
    cs = list(cs)
    for i in range(len(cs)-1):
        for j in range(len(cs)-2,i-1,-1):
            cs[j] += s*cs[j+1]
    return cs

def proposal(cols):
    roots = []
    for cs in cols:
        rr = np.roots(np.array(cs[::-1],dtype=float)/max(map(float,map(abs,cs))))
        if len(rr) != len(cs)-1 or max(abs(rr.imag)) > 1e-8 or max(rr.real) >= 0:
            return None
        roots.append(sorted(rr.real))
    d = len(roots[0])
    cuts = []
    for i in range(d-1):
        a,b = max(r[i] for r in roots), min(r[i+1] for r in roots)
        if a >= b:
            return None
        q = 1
        while (b-a)*q < 5:
            q *= 2
        f = Fraction(round((a+b)*q/2),q)
        if not (a < f < b):
            return None
        cuts.append((f.numerator,f.denominator))
    return tuple(cuts)

@cache
def weights_at(cuts,d):
    assert len(cuts) == d-1 and all(p < 0 and q > 0 for p,q in cuts)
    assert all(p*v < u*q for (p,q),(u,v) in zip(cuts,cuts[1:]))
    return [tuple((-1)**(d-i)*p**k*q**(d-k) for k in range(d+1))
            for i,(p,q) in enumerate(cuts,1)]

cutbank = {}
def testcols(cols,cuts):
    if not cuts or not all(c[0] >= 0 and c[-1] >= 0 for c in cols):
        return False
    if not (cols[0][0] > 0 and cols[0][-1] > 0):
        return False
    for w in weights_at(cuts,len(cols[0])-1):
        signs = [sum(a*b for a,b in zip(c,w)) for c in cols]
        if signs[0] <= 0 or min(signs) < 0:
            return False
    return True

def cert(n,rows):
    for s in (0,1,2,4,8,16,32):
        cols = [col for col in zip(*(shifted(r,s) for r in rows)) if any(col)]
        key = (n,s)
        bank = cutbank.setdefault(key,[])
        found = next((cuts for cuts in bank if testcols(cols,cuts)),None)
        if not found:
            for sample in ((cols[0],cols[-1]), cols):
                cuts = proposal(sample)
                if testcols(cols,cuts):
                    found = cuts
                    if len(bank) < 10:
                        bank.append(cuts)
                    break
        if found:
            for z in range(1,s):
                d = len(rows)-1
                check = sturm(at(rows,z))
                if check != (d,d,0,0):
                    return ("inspect",z,check)
            return (s,found)
    return ("inspect",[(z,sturm(at(rows,z))) for z in (1,2,3,7,32,1000,10**8)])

atlas = nx.graph_atlas_g()
small = {p: sorted({canon(p,graph(F.edges)) for F in atlas if len(F) == p})
         for p in range(1,8)}
check = gamma(5,canon(5,graph((i,(i+1)%5) for i in range(5))),4)
assert at(check,2) == [7666995,680387340,6123060472,8817841136,1126644800]
assert sturm(at(check,2)) == (4,4,0,0)
print("independent direct-inversion match for K4,5 + cycle; bits",W,flush=True)

class TimeLimit(Exception):
    pass
def stop(sig,frame):
    raise TimeLimit
signal.signal(signal.SIGALRM,stop)
signal.alarm(262)
counts = Counter()
exceptions = []
last = None
try:
    for n in range(9,R+1):
        hist = Counter()
        for p in range(1,8):
            b = n-p
            for m in small[p]:
                rows = gamma(p,m,b)
                res = cert(n,rows)
                hist[res[0]] += 1
                counts[n,res[0]] += 1
                last = (n,p,m)
                if res[0] == "inspect":
                    exceptions.append((n,p,m,res))
                    print("EXCEPTION",exceptions[-1],flush=True)
                    if len(exceptions) >= 5:
                        raise TimeLimit
        print("rank",n,"cases by certified real tail origin",dict(hist),
              "seconds",round(time.monotonic()-start,1),flush=True)
        if n in (11,15,19,21):
            p = 7
            m = canon(p,graph((i,(i+1)%p) for i in range(p)))
            rows = gamma(p,m,n-p)
            print("cycle interior sample K_%s,7 + C7"%(n-p),"gamma at 2",at(rows,2),
                  "Sturm",sturm(at(rows,2)),"certificate",cert(n,rows),flush=True)
except TimeLimit:
    print("stopped; only finished cases counted",flush=True)
finally:
    signal.alarm(0)
print("counts",dict(counts),"exceptions",exceptions,"last",last,
      "H cache",H.cache_info(),"seconds",round(time.monotonic()-start,1))
```
