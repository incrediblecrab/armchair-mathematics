```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import reduce
from operator import and_, or_
from math import comb, prod
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def profiles(c):
    return product(*(range(a + 1) for a in c))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m -= b

def mask(row):
    return int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")

def chains(a, b):
    C = [[(x,j) for x in range(a-j+1)] + [(a-j,y) for y in range(j+1,b+1)]
         for j in range(min(a,b)+1)]
    flat = [x for A in C for x in A]
    assert len(set(flat)) == len(flat) == (a+1)*(b+1)
    for A in C:
        assert sum(A[0]) + sum(A[-1]) == a+b
        assert all((u[0]-v[0],u[1]-v[1]) in ((1,0),(0,1)) for v,u in zip(A,A[1:]))
    return C

def run(c, deadline):
    D = (sum(c)-3)//2
    pts = list(profiles(c))
    N = len(pts)
    idx = {p:i for i,p in enumerate(pts)}
    r,w = (sum(sum(p)==h for p in pts) for h in (D,D+1))
    options = []
    for q in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
        i,j,k,l = q
        rectangles = list(product(chains(c[i],c[j]), chains(c[k],c[l])))
        raw = refsum = widths = 0
        for A,B in rectangles:
            ref = sum(sum(x)+sum(y)==D for x,y in product(A,B))
            small,large = sorted((len(A),len(B)))
            assert small-ref == int(large-small==1)
            refsum += ref
            widths += small
            if small>ref:
                raw += large
        assert (refsum,widths) == (r,w)
        options.append((raw,q,rectangles))
    raw,q,rectangles = min(options)
    log = Counter()
    if r==w:
        assert raw==0
        return ("width",r,w,0,0,log,None)

    roots = []
    for A,B in rectangles:
        if abs(len(A)-len(B))!=1:
            continue
        swap = len(B)<len(A)
        short,long = (B,A) if swap else (A,B)
        for omit in range(len(long)):
            F = 0
            for a,b in zip(short,reversed(long[:omit]+long[omit+1:])):
                point = [0]*4
                for j,v in zip(q,b+a if swap else a+b):
                    point[j] = v
                F |= 1<<idx[tuple(point)]
            roots.append(F)
    assert len(roots)==len(set(roots))==raw

    sym = [q for q in permutations(range(4)) if tuple(c[i] for i in q)==c]
    reps = []
    covered = set()
    for F in roots:
        if F in covered:
            continue
        reps.append(F)
        for q in sym:
            for flip in (False,True):
                orbit = 0
                for i in bits(F):
                    f = pts[i]
                    image = tuple(c[j]-f[k] if flip else f[k] for j,k in enumerate(q))
                    orbit |= 1<<idx[image]
                covered.add(orbit)
    assert set(roots)<=covered

    v = np.asarray(pts,dtype=np.int8)
    le = (v[:,None,:]<=v[None,:,:]).all(axis=2)
    comparable = list(map(mask,le|le.T))
    np.fill_diagonal(le,False)
    up = list(map(mask,le))
    matrix = csr_matrix(le.astype(np.int8))
    full = (1<<N)-1
    intervals = [{(a,b):mask((v[:,i]>=a)&(v[:,i]<=b))
                  for a in range(ci+1) for b in range(a,ci+1)}
                 for i,ci in enumerate(c)]
    probes = []
    for p in pts:
        if sum(p)==D+1:
            boxes = [reduce(and_,(I[x,x+ci-pi] for I,x,ci,pi in zip(intervals,t,c,p)))
                     for t in profiles(p)]
            probes.append((p,boxes))
    probes.sort(key=lambda z:len(z[1]))

    def maximum(U,need):
        ids = np.fromiter(bits(U),dtype=np.int32,count=U.bit_count())
        M = matrix[ids,:][:,ids]
        match = maximum_bipartite_matching(M,perm_type="column")
        matched = np.flatnonzero(match>=0)
        right = match[matched]
        assert len(np.unique(right))==len(right) and le[ids[matched],ids[right]].all()
        width = len(ids)-len(right)
        if width<need:
            return 0
        rev = dict(zip(map(int,ids[right]),map(int,ids[matched])))
        L = sum(1<<int(i) for i in ids[match<0])
        new,R = L,0
        while new:
            rnew = reduce(or_,(up[i] for i in bits(new)),0)&U&~R
            R |= rnew
            new = sum(1<<rev[i] for i in bits(rnew))&~L
            L |= new
        A = L&~R
        assert A.bit_count()==width and all(comparable[i]&A==1<<i for i in bits(A))
        return A

    for F in reps:
        assert all(comparable[i]&F==1<<i for i in bits(F))
        need = r+1-F.bit_count()
        seen = set()

        def node(U):
            if monotonic()>deadline:
                raise TimeoutError
            log["nodes"] += 1
            if U in seen:
                log["duplicate"] += 1
                return
            seen.add(U)
            if U.bit_count()<need:
                log["size"] += 1
                return
            A = maximum(U,need) if need>0 else 0
            if A.bit_count()<need:
                log["matching"] += 1
                return
            best = score = None
            for p,boxes in probes:
                opts = []
                for B in boxes:
                    if B&F:
                        continue
                    if not B&A:
                        break
                    opts.append(B&U)
                else:
                    if not opts:
                        log["forced"] += 1
                        return
                    minimal = []
                    for b in sorted(opts,key=int.bit_count):
                        if not any(z&b==z for z in minimal):
                            minimal.append(b)
                    s = (len(minimal),-min((b&A).bit_count() for b in minimal),
                         -min(b.bit_count() for b in minimal))
                    if score is None or s<score:
                        best,score = minimal,s
            if best is None:
                W = F|A
                chosen = [pts[i] for i in bits(W)]
                assert len(chosen)>r and all(comparable[i]&W==1<<i for i in bits(W))
                cert = {p:next(t for t,B in zip(profiles(p),boxes) if not B&W)
                        for p,boxes in probes}
                for p,t in cert.items():
                    assert not any(all(x<=y<=x+a-b for x,y,a,b in zip(t,f,c,p)) for f in chosen)
                return (chosen,cert)
            log["branch"] += 1
            for b in best:
                ans = node(U&~b)
                if ans is not None:
                    return ans

        U = full&~reduce(or_,(comparable[i] for i in bits(F)),0)
        ans = node(U)
        if ans is not None:
            return ("witness",r,w,raw,len(reps),log,ans)
        log["completed_roots"] += 1
    return ("closed",r,w,raw,len(reps),log,None)

parents = [m for m in combinations_with_replacement(range(1,7),4) if sum(m)==15]
def shifts(m):
    return product(*(range(a//2+1) for a in m))
def residual(m,s):
    return tuple(sorted(a-2*b for a,b in zip(m,s)))
cases = sorted({residual(m,s) for m in parents for s in shifts(m)},key=lambda c:(sum(c),c))
deadline = monotonic()+265
records = {}
by_sum = defaultdict(Counter)
positive = Counter()
for c in cases:
    try:
        rec = run(c,deadline)
    except TimeoutError:
        print("TIMEOUT",c,flush=True)
        break
    records[c] = rec
    status,r,w,raw,nroots,log,ans = rec
    h = by_sum[sum(c)]
    h.update({status:1,"raw":raw,"roots":nroots})
    h.update(log)
    if min(c)>0:
        positive[status] += 1
    if c in parents:
        print("PARENT",c,status,"rank,width,raw,roots,nodes",r,w,raw,nroots,log["nodes"],flush=True)
    if ans is not None:
        print("RESIDUAL WITNESS",c,ans,flush=True)
        break

for s,h in sorted(by_sum.items()):
    print("SUM",s,dict(h))
print("TOTAL",dict(sum(by_sum.values(),Counter())),"strictly positive",dict(positive),
      "grids",len(records),"/",len(cases))
for m in parents:
    upper = 0
    used = set()
    for s in shifts(m):
        c = residual(m,s)
        used.add(c)
        assert 6-sum(s)==(sum(c)-3)//2
        coeff = prod(comb(a,b)-(comb(a,b-1) if b else 0) for a,b in zip(m,s))
        upper += coeff*sum(sum(f)==6-sum(s) for f in profiles(c))
    layer = sum(prod(comb(a,x) for a,x in zip(m,f)) for f in profiles(m) if sum(f)==6)
    assert upper==layer==comb(15,6)==5005
    ok = all(c in records and records[c][0] in ("closed","width") for c in used)
    print("WEIGHTED",m,"distinct residuals",len(used),"rank expansion",upper,"certified",ok)
```
