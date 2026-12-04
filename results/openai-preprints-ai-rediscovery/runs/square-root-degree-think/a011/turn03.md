```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, gcd
from fractions import Fraction
from time import monotonic
import numpy as np

start = monotonic()
deadline = start + 255

# For each subset orbit record its size and its immediate lower neighbours,
# counted with multiplicity. No invariance under complement is imposed.
def permutation_model(n, generators):
    tabs = []
    for g in generators:
        def tab(part):
            a = [0]
            for j in part:
                a += [v | (1 << g[j]) for v in a]
            return a
        tabs.append((tab(range(8)), tab(range(8,n))))
    order = [-1] * (1 << n)
    reps, sizes = [], []
    for y in range(1 << n):
        if order[y] != -1:
            continue
        i = len(reps)
        order[y] = i
        q = [y]
        for x in q:
            for lo, hi in tabs:
                z = lo[x & 255] | hi[x >> 8]
                if order[z] == -1:
                    order[z] = i
                    q.append(z)
        reps.append(y)
        sizes.append(len(q))
    perm = sorted(range(len(reps)), key=lambda i: reps[i].bit_count())
    rev = {i:j for j,i in enumerate(perm)}
    labels = [reps[i] for i in perm]
    down = []
    for x in labels:
        down.append(Counter(rev[order[x ^ (1 << i)]] for i in range(n) if x >> i & 1))
    return labels, [x.bit_count() for x in labels], [sizes[i] for i in perm], down

def block_model(blocks, width, extra):
    labels = sorted(product(combinations_with_replacement(range(width+1), blocks),
                            range(extra+1)), key=lambda r: sum(r[0])+r[1])
    ids = {x:i for i,x in enumerate(labels)}
    sizes, down = [], []
    for a,e in labels:
        mult = factorial(blocks)
        for t in Counter(a).values():
            mult //= factorial(t)
        v = mult * comb(extra,e)
        row = Counter()
        for i,k in enumerate(a):
            v *= comb(width,k)
            if k:
                b = list(a)
                b[i] -= 1
                row[ids[tuple(sorted(b)),e]] += k
        if e:
            row[ids[a,e-1]] += e
        sizes.append(v)
        down.append(row)
    return labels, [sum(a)+e for a,e in labels], sizes, down

class Found(Exception): pass

def half_sums(coeffs):
    a = np.array([0], dtype=np.int64)
    for c in coeffs:
        a = np.concatenate((a, a+c))
    return a

def search(name, model, d):
    labels, levels, sizes, down = model
    n = max(levels)
    l = sum(k <= d for k in levels)
    m = l-1   # fix b(empty)=0, since complement preserves absolute coefficients
    if not (1 <= m <= 39 and d < n):
        return
    k = np.array(levels[:l], dtype=np.int64)
    sz = np.array(sizes[:l], dtype=np.int64)
    inc = np.zeros((len(labels),l), dtype=np.int64)
    for i,lev in enumerate(levels):
        if i < l:
            inc[i,i] = 1
        if lev:
            num = sum(v*inc[p] for p,v in down[i].items())
            ix = k < lev
            inc[i,ix] = num[ix] // (lev-k[ix])
    # Möbius interpolation from the degree-d Hamming ball. Each row of X
    # predicts a high-orbit bit, as an integer linear form in low-orbit bits.
    X = inc[l:].copy()
    for i,lev in enumerate(levels[l:]):
        X[i] *= np.array([(-1)**(d-int(j))*comb(lev-int(j)-1,d-int(j))
                          for j in k],dtype=np.int64)
    assert max(sum(abs(int(v)) for v in row) for row in X) < 2**62

    # Walsh numerators of h=1-2b, scaled by 2^d, from the same low bits.
    mob = inc[:l] * (1 - 2*((k[:,None]-k[None,:]) % 2))
    above = inc[:l].T * sz[None,:] // sz[:,None]
    F = ((1-2*(k%2))[:,None] * above * (2**(d-k))[None,:]) @ mob
    singles = np.flatnonzero(k==1)
    # h lifts to z*h(zx). Even supports acquire z, odd supports do not.
    masks = np.column_stack((inc[:l,singles], (k%2)==0))
    dim = masks.shape[1]
    top = 14 if dim==2 else (6 if dim==3 else 3)
    weights = np.array([t for t in product(range(top+1),repeat=dim)
                        if gcd(*t)==1],dtype=np.int64)
    caprows = masks @ (weights**2).T

    # Match the predictions on several high orbits first. Overflow is
    # intentional ONLY in the hash; every match is tested over the integers.
    rng = np.random.default_rng(952731)
    r = min(4,len(X))
    selected = list(range(len(X)-r,len(X)))
    salt = rng.integers(1, 2**61, size=r, dtype=np.int64)
    perm = rng.permutation(m)+1
    cols = (salt @ X[selected])[perm]
    h = m//2
    left, right = half_sums(cols[:h]), half_sums(cols[h:])
    sort = np.argsort(left)
    left = left[sort]
    targets = np.unique(half_sums(salt))
    checked = 0
    feasible = 0
    best = Fraction(0)
    seen = set()
    for target in targets:
        for base in range(0,len(right),8192):
            if monotonic() >= deadline:
                print("TIME LIMIT",name,d,flush=True)
                return
            need = target-right[base:base+8192]
            lower = left.searchsorted(need)
            ct = left.searchsorted(need,side="right")-lower
            total = int(ct.sum())
            if not total:
                continue
            checked += total
            if checked > 4000000:
                print("MATCH LIMIT",name,d,flush=True)
                return
            rr = np.repeat(np.arange(len(ct)),ct)
            ll = lower[rr]+np.arange(total)-np.repeat(np.cumsum(ct)-ct,ct)
            aa, bb = sort[ll], rr+base
            for off in range(0,total,2048):
                A,B = aa[off:off+2048],bb[off:off+2048]
                low = np.zeros((len(A),l),dtype=np.int64)
                low[:,perm[:h]] = (A[:,None] >> np.arange(h)) & 1
                low[:,perm[h:]] = (B[:,None] >> np.arange(m-h)) & 1
                for rows in np.array_split(X[::-1],max(1,len(X)//12)):
                    v = low @ rows.T
                    low = low[((v==0)|(v==1)).all(axis=1)]
                    if not len(low):
                        break
                feasible += len(low)
                for bits in low:
                    f = -2*(F @ bits)
                    f[0] += 2**d
                    assert sum(int(x)**2*int(y) for x,y in zip(f,sz)) == 4**d
                    gain = np.append(abs(f[singles])*sz[singles],abs(f[0]))
                    supp = f!=0
                    key = (tuple(gain),tuple(map(tuple,np.unique(masks[supp],axis=0))))
                    if key in seen:
                        continue
                    seen.add(key)
                    best = max(best,Fraction(int(gain.sum()),2**d))
                    cap = caprows[supp].max(axis=0)
                    score = weights @ gain
                    wins = np.flatnonzero(score**2 > (4**d)*cap)
                    if len(wins):
                        j = wins[0]
                        print("STRICT WITNESS",name,"degree cap",d,
                              "weights",weights[j].tolist(),"gain numerator",int(score[j]),
                              "denominator",2**d,"squared support cost",int(cap[j]),
                              "\nlow orbits with bit one:",
                              [labels[i] for i in np.flatnonzero(bits)],flush=True)
                        raise Found
    print("EXHAUSTED",name,"d",d,"free bits",m,"Boolean tables up to output sign",
          feasible,"max lifted singleton mass",str(best),flush=True)

def linear_group(affine):
    pts = list(range(0 if affine else 1,16))
    fs = [lambda x: ((x<<1)&15)|(x>>3), lambda x:x^((x&1)<<1)]
    if affine:
        fs.append(lambda x:x^1)
    return permutation_model(len(pts),[[pts.index(f(x)) for x in pts] for f in fs])

def projective(q,nonsquare):
    pts = range(q+1)   # q denotes infinity
    return permutation_model(q+1,[
        [(x+1)%q if x<q else q for x in pts],
        [0 if x==q else q if x==0 else (-pow(x,-1,q))%q for x in pts],
        [nonsquare*x%q if x<q else q for x in pts]])

def graph(v,vertex_bits):
    pts = list(combinations(range(v),2))
    if vertex_bits:
        pts += [(x,) for x in range(v)]
    gens = []
    for p in ([1,0]+list(range(2,v)),list(range(1,v))+[0]):
        gens.append([pts.index(tuple(sorted(p[i] for i in t))) for t in pts])
    return permutation_model(len(pts),gens)

try:
    for name,builder in [
        ("GL4 on 15",lambda:linear_group(False)),
        ("AGL4 on 16",lambda:linear_group(True)),
        ("S6 on 15 edges",lambda:graph(6,False)),
        ("PGL2(17) on 18",lambda:projective(17,3)),
        ("PGL2(19) on 20",lambda:projective(19,2)),
        ("S5 on 5 vertices and 10 edges",lambda:graph(5,True)),
    ]:
        if monotonic() >= deadline:
            break
        model = builder()
        print(name,"low orbit counts",[sum(k<=d for k in model[1]) for d in (5,7,9)],flush=True)
        for d in (7,9,5):
            search(name,model,d)
    for blocks,width in [(5,3),(3,5),(8,2),(4,4),(2,8),(6,3),(3,6),
                         (9,2),(5,4),(4,5),(10,2),(2,10),(7,3),(3,7),
                         (12,2),(2,12),(8,3),(3,8),(15,2),(2,15)]:
        for extra in (0,1,2,3):
            if monotonic() >= deadline:
                break
            model = block_model(blocks,width,extra)
            for d in (7,9,5,11):
                search(("blocks",blocks,width,"extra",extra),model,d)
except Found:
    pass
```
