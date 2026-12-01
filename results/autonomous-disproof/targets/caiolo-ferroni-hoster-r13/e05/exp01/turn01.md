```python
from pathlib import Path
from tempfile import mkstemp
import os

src = r'''
from collections import Counter, defaultdict
from functools import cache
from math import comb, gcd

def canon(c):
    (a,A),(b,B),(d,D) = sorted(((c[1],c[6]),(c[2],c[5]),(c[4],c[3])))
    return (c[0],a,b,D,d,B,A,c[7],c[8])

def dim(c):
    return sum(c)+c[8]

def dims(c):
    o,a,b,ab,d,ad,bd,t,e = c
    return ((a+ab+ad+t+e,b+ab+bd+t+e,d+ad+bd+t+e),
            (bd+t,ad+t,ab+t))

@cache
def points(c):
    u,p = dims(c)
    return (1<<dim(c))-sum(1<<j for j in u)+sum(1<<j for j in p)-(1<<c[7])

def cores(bound):
    ans = set()
    blocks = (0,1,2,3,4,5,6,8)
    def visit(i,c,b):
        if i==len(blocks):
            ans.add(canon(c))
            return
        m = blocks[i]
        cost = (1,1,1) if m==8 else tuple(int(not (m & k)) for k in (1,2,4))
        for v in range(1+min(s for s,h in zip(b,cost) if h)):
            c[m] = v
            visit(i+1,c,tuple(s-v*h for s,h in zip(b,cost)))
        c[m] = 0
    visit(0,[0]*9,(bound,)*3)
    return sorted(ans)

@cache
def delta(support, special):
    # support records nonzero covectors on coordinate isotypic blocks.
    # special is the mask of nonzero restrictions on the three special lines.
    a = special
    for m in range(8):
        if support>>m & 1:
            a |= m
    tr = (support>>7)&1
    h = 7 if tr else sum(i for i in (1,2,4) if support>>(7^i)&1)
    rel = h | (7 if special==7 else (7^special) if special else 0)
    k = min(2,rel.bit_count())
    da,db,dd = (int(bool(a&i)) for i in (1,2,4))
    A,B,D = (int(bool(h&i)) for i in (1,2,4))
    de = A+B+D-tr-k
    return (-1+a.bit_count()-k,
            -da+B+D-tr-de,-db+A+D-tr-de,-D+tr,
            -dd+A+B-tr-de,-B+tr,-A+tr,-tr,de)

@cache
def hyper(c):
    supports = [(0,1)]
    for m,v in enumerate(c[:8]):
        if v:
            w = (1<<v)-1
            supports += [(s|(1<<m),k*w) for s,k in supports]
    b = (1<<c[8])-1
    special = [(0,1)]
    if b:
        special += [(i,b) for i in (3,5,6)]
    if b>1:
        special.append((7,b*(b-1)))
    out = Counter()
    for s,k in supports:
        for i,v in special:
            if s or i:
                d = delta(s,i)
                h = canon(tuple(a+b for a,b in zip(c,d)))
                assert min(h)>=0 and dim(h)==dim(c)-1
                out[h] += k*v
    assert sum(out.values())==(1<<dim(c))-1
    return tuple(out.items())

@cache
def spanned(c):
    return all(points(h)<points(c) for h,k in hyper(c))

# Pack polynomial coefficients by evaluation at X. A flag can be refined
# to a saturated flag, with at most 2^n choices of selected ranks. The
# product of the interval weights has coefficient l1 norm at most 2^n.
BITS = 192
X = 1<<BITS
geom = [(X**(k+1)-1)//(X-1) for k in range(17)]
MAXJ = 11

@cache
def sums(c):
    # Entry j sums the dual augmented polynomial of [0,U] over spanned
    # j-spaces U in c. Nonspanned hyperplanes still transmit lower flags.
    n = dim(c)
    if n==0:
        return (1,)
    acc = [0]*(min(MAXJ,n-1)+1)
    for h,m in hyper(c):
        for j,v in enumerate(sums(h)):
            acc[j] += m*v
    for j,v in enumerate(acc):
        acc[j],rem = divmod(v,(1<<(n-j))-1)
        assert not rem
    if n<=MAXJ:
        f = sum((-1)**(n-j-1)*geom[n-j]*v for j,v in enumerate(acc)) if spanned(c) else 0
        acc.append(f)
    return tuple(acc)

def chow(c,r):
    # Propositions 4.6-4.7: H*=D^{-1}A. Combine the two contributions
    # with last proper rank j to get (-1)^(r-j-1) [r-j]_x.
    y = sum((-1)**(r-j-1)*geom[r-j-1]*v for j,v in enumerate(sums(c)[:r]))
    assert y>0
    h = []
    for _ in range(r):
        y,a = divmod(y,X)
        h.append(a)
    assert y==0 and h==h[::-1] and h[0]>0
    return tuple(h)

def gamma(h):
    R = len(h)-1
    g = []
    for j in range(R//2+1):
        g.append(h[j]-sum(v*comb(R-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p]

def negrem(p,q):
    b = q if q[-1]>0 else [-v for v in q]
    a = list(p)
    while len(a)>=len(b):
        j = len(a)-len(b)
        lc = a[-1]
        a = [v*b[-1] for v in a]
        for k,v in enumerate(b):
            a[j+k] -= lc*v
        a = primitive(a)
    return [-v for v in a]

def variations(vals):
    s = [v>0 for v in vals if v]
    return sum(a!=b for a,b in zip(s,s[1:]))

def sturm(g):
    p = primitive(g)
    assert p
    if not p[0]:
        q = p[:]
        while not q[0]:
            q.pop(0)
        deg,vm,v0,_ = sturm(q)
        return deg+1,vm,v0,1
    seq = [p]
    if len(p)>1:
        seq.append(primitive([i*p[i] for i in range(1,len(p))]))
        while True:
            v = negrem(seq[-2],seq[-1])
            if not v:
                break
            seq.append(v)
        if len(seq[-1])>1:
            import sympy as sy
            z = sy.Symbol('z')
            q = sy.Poly.from_list(p[::-1],z).sqf_part()
            return sturm(tuple(map(int,reversed(q.all_coeffs()))))
    return (len(p)-1,
            variations(q[-1]*(-1)**(len(q)-1) for q in seq),
            variations(q[0] for q in seq),0)

def sweep():
    seeds = [c for c in cores(4) if all(2<=dim(c)-u<=4 for u in dims(c)[0])]
    print("core types before imposing ambient dimension:",len(seeds),flush=True)
    stats = Counter()
    failures = []
    for n in range(8,17):
        groups = defaultdict(set)
        good = dropped = tested = 0
        for b in seeds:
            t = n-dim(b)
            if t<0:
                continue
            c = b[:7]+(t,b[8])
            if not spanned(c):
                dropped += 1
                continue
            good += 1
            u,p = dims(c)
            groups[tuple(sorted(zip(u,p)))].add(t)
            for r in range(7,min(n,12)+1):
                h = chow(c,r)
                g = gamma(h)
                d,vm,v0,zero = sturm(g)
                tested += 1
                stats[r,d,vm,v0,zero] += 1
                if vm-v0+zero!=d:
                    failures.append((c,r,h,g,(d,vm,v0,zero)))
                if n==r==8 and u==(6,6,6) and p==(4,4,4):
                    print("matched checkpoint:",c,"size",points(c),"H",h,"G",g,"Sturm",(d,vm,v0,zero),flush=True)
        print("n, spanning types, excluded, truncation cases, groups with varying triple:",
              n,good,dropped,tested,sum(len(v)>1 for v in groups.values()),flush=True)
    print("counts by (r,square-free degree,V(-inf),V(0),zero):",sorted(stats.items()))
    print("failure count:",len(failures),"first:",failures[:1])
'''
fd, name = mkstemp(prefix="binary_triple_", suffix=".py", dir=".")
with os.fdopen(fd, "w") as f:
    f.write(src)
print("module:", Path(name).name, flush=True)
exec(compile(src, name, "exec"))
sweep()
```
