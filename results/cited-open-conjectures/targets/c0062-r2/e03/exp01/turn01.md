```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="macdonald-layers-"))
src = r'''
from collections import Counter
from functools import cache
from itertools import combinations, accumulate
from math import factorial, prod
import gzip, json, time

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((r,) + x for r in range(min(n, cap), 0, -1)
                 for x in parts(n-r, r))

@cache
def kostka(lam, wt):
    if not wt:
        return int(not lam)
    return sum(kostka(v, wt[:-1])
               for v in parts(sum(lam)-wt[-1], lam[0])
               if len(v) <= len(lam)
               and all(r >= (v[i] if i < len(v) else 0) >= s
                       for i, (r,s) in enumerate(zip(lam, lam[1:]+(0,)))))

@cache
def subsets(mask, r):
    bits = tuple(1 << i for i in range(mask.bit_length()) if mask >> i & 1)
    return tuple(map(sum, combinations(bits, r)))

def digits(x, w):
    base = 1 << w
    pos = 0
    while x:
        c = x & (base-1)
        if c >= base//2:
            c -= base
        if c:
            yield pos, c
        x = (x-c) >> w
        pos += 1

def pack(poly, w, stride):
    return sum(c << (w*(a*stride+b)) for a,b,c in poly)

def schur_column(lam, P, ordinary):
    # HHL for t^n(lam) * modified_H_lam[X;q,1/t].
    # French rows, numbered from the bottom. Reading order starts at the top.
    n = sum(lam)
    cells = [(r,c) for r in reversed(range(len(lam))) for c in range(lam[r])]
    stride = 1 + sum(r*v for r,v in enumerate(lam))
    # Alternant extraction of any Schur coefficient uses at most n! signed
    # monomial coefficients, each of l1 norm at most n!.
    w = (2*factorial(n)**2).bit_length()+1
    full = (1 << n)-1
    attack, below, bonus = [], [], []
    offset = 0
    for i,(r,c) in enumerate(cells):
        attack.append(sum(1 << j for j,(s,d) in enumerate(cells) if j > i
                          and (s == r or (s == r-1 and d < c))))
        below.append((1 << cells.index((r-1,c))) if r else 0)
        arm = lam[r]-c-1
        leg = sum(v > c for v in lam[r+1:])
        bonus.append(arm*stride + leg+1 if r else 0)
        if r:
            offset += arm
    single = [[w*((mask & attack[j]).bit_count()*stride
                  + (0 if mask & below[j] else bonus[j]))
               for j in range(n)] for mask in range(full+1)]

    @cache
    def shift(used, block):
        if not block:
            return 0
        bit = block & -block
        return single[used][bit.bit_length()-1] + shift(used, block-bit)

    @cache
    def fill(mask, content):
        if not mask:
            return 1
        used = full ^ mask
        return sum(fill(mask ^ block, content[1:]) << shift(used,block)
                   for block in subsets(mask,content[0]))

    schur = []
    off = w*stride*offset
    for i,mu in enumerate(P):
        x = fill(full, mu)
        assert not (x & ((1 << off)-1))
        x = (x >> off) - sum(ordinary[j][i]*schur[j] for j in range(i))
        schur.append(x)
    fill.cache_clear()
    shift.cache_clear()
    result = [[(*divmod(pos,stride), c) for pos,c in digits(x,w)] for x in schur]
    assert all(c > 0 for row in result for a,b,c in row)
    return result

def make(n):
    P = parts(n,n)
    m = len(P)
    ordinary = [[kostka(v,mu) for mu in P] for v in P]
    H = [schur_column(lam,P,ordinary) for lam in P]  # source, then Schur row
    K = [[[z for z in H[j][i] if z[0] == 0] for j in range(m)] for i in range(m)]
    assert all(K[i][i] == [(0,0,1)] for i in range(m))
    assert all(not K[i][j] for i in range(m) for j in range(i))
    assert all(sum(c for a,b,c in K[i][j]) == ordinary[i][j]
               for i in range(m) for j in range(m))

    # Rigorous digit and layer separation for the signed triangular solve.
    norms, degs = [0]*m, [0]*m
    for i in reversed(range(m)):
        norms[i] = max(sum(c for a,b,c in col[i]) for col in H)
        degs[i] = max(b for col in H for a,b,c in col[i])
        for j in range(i+1,m):
            if K[i][j]:
                norms[i] += sum(c for a,b,c in K[i][j])*norms[j]
                degs[i] = max(degs[i], max(b for a,b,c in K[i][j])+degs[j])
    bf = [[r for f in Counter(mu).values() for r in range(1,f+1)] for mu in P]
    w = (2*max(norms)*(1 << n)).bit_length()+1
    stride = 1+max(d+sum(f) for d,f in zip(degs,bf))
    T = 1 << w
    km = [[pack(e,w,stride) for e in row] for row in K]
    bs = [prod(1-T**r for r in f) for f in bf]
    data = []
    for j,lam in enumerate(P):
        x = [0]*m
        armslegs = [(rlen-c-1, 1+sum(v>c for v in lam[r+1:]))
                    for r,rlen in enumerate(lam) for c in range(rlen)]
        diag = prod(1-(1 << (w*(a*stride+b))) for a,b in armslegs)
        for i in reversed(range(m)):
            x[i] = pack(H[j][i],w,stride)-sum(km[i][h]*x[h] for h in range(i+1,m))
            A = x[i]*bs[i]
            if j == i:
                assert A == diag
            assert bool(A) == bool(ordinary[j][i])
            if not A:
                continue
            terms = [(*divmod(p,stride),c) for p,c in digits(A,w)]
            # At q=t we must recover K_{lambda,mu}(t) times the hook product.
            assert sum(c*T**(a+b) for a,b,c in terms) == (
                km[j][i]*prod(1-T**(a+b) for a,b in armslegs))
            data.append((j,i,terms))
    return P,data

def quot(terms,k,n):
    p = [0]*(1+max(k*a+b for a,b,c in terms))
    for a,b,c in terms:
        p[k*a+b] += c
    for _ in range(n):
        p = list(accumulate(p))
        assert p.pop() == 0, ("nonzero remainder",k)
    return p

def firsts(vals):
    while vals:
        yield vals[0]
        vals = [b-a for a,b in zip(vals,vals[1:])]

def check(n,P,data):
    counts = Counter()
    flags, witness, checkpoints = [], [], []
    for j,h,terms in data:
        lam,mu = P[j],P[h]
        B = max(b for a,b,c in terms)
        M = max(a for a,b,c in terms)
        Q = {}
        for k in range(1,B+n+3):
            p = quot(terms,k,n)
            Q[k] = p
            if min(p) < 0:
                d = next(d for d,c in enumerate(p) if c < 0)
                witness.append((lam,mu,k,d,p[d]))
            if k <= B+2:
                counts["finite_quotients"] += 1
            if k in (2,3):
                lo = next(d for d,c in enumerate(p) if c)
                hi = max(d for d,c in enumerate(p) if c)
                assert hi == k*sum(v*(v-1)//2 for v in lam)+sum(i*v for i,v in enumerate(mu))
                assert p[hi] == 1
                counts["k23_zeros"] += p[:hi+1].count(0)
                counts["k23_positive"] += sum(c>0 for c in p[:hi+1])
                counts["k23_interior_zeros"] += p[lo:hi+1].count(0)
        def val(k,d):
            return Q[k][d] if d < len(Q[k]) else 0
        for i in range(M+1):
            for s in range(B+1):
                counts["bands"] += 1
                dif = list(firsts([val(k,k*i+s) for k in range(B+3,B+n+3)]))
                if min(dif) < 0:
                    flags.append(("band",j,h,i,s,dif))
            if i == M:
                continue
            counts["gaps"] += 1
            tri = [[val(B+1+u+v,(B+1+u+v)*i+B+u)
                    for v in range(n-u)] for u in range(n)]
            for order in range(n):
                dif = list(firsts(tri[0]))
                if min(dif) < 0:
                    flags.append(("gap",j,h,i,order,dif))
                tri = [[y-x for x,y in zip(row,nxt)] for row,nxt in zip(tri,tri[1:])]
        if n == 8 and lam in ((5,2,1),(4,3,1)) and mu == (3,2,2,1):
            checkpoints.append((lam,mu,B,M,val(11,55)))
    return dict(counts),flags,witness,checkpoints

def run(root,n):
    start = time.monotonic()
    P,data = make(n)
    with gzip.open(root/f"A{n}.json.gz","wt") as f:
        json.dump((P,data),f,separators=(",",":"))
    counts,flags,wit,ck = check(n,P,data)
    with gzip.open(root/f"flags{n}.json.gz","wt") as f:
        json.dump((flags,wit),f)
    print("n",n,"pairs",len(data),counts,"failed differences",len(flags),
          "actual negatives",len(wit),"checks",ck,"seconds",round(time.monotonic()-start,2),
          flush=True)
    if flags or wit:
        print("first flags",flags[:2],"first negatives",wit[:2],flush=True)
'''
(work/"layers.py").write_text(src)
print("private work directory",work,flush=True)
exec(compile(src,str(work/"layers.py"),"exec"))
for n in range(1,9):
    run(work,n)
```
