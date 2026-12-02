```python
from collections import Counter, defaultdict
from itertools import permutations
from math import comb, factorial, frexp, gcd, isfinite, prod, sqrt
from functools import reduce
import numpy as np

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def primitive(a):
    a = trim(a)
    if a:
        c = reduce(gcd, (abs(v) for v in a))
        return [v // c for v in a]
    return a

def sturm(g):
    p = primitive(list(g))
    seq = [p]
    q = primitive([i*p[i] for i in range(1, len(p))])
    while q:
        seq.append(q)
        r = p[:]
        while len(r) >= len(q):
            a, b = r[-1], q[-1]
            k = len(r) - len(q)
            r = [abs(b)*v for v in r]
            a = a if b > 0 else -a
            for i, v in enumerate(q):
                r[k+i] -= a*v
            r = primitive(r)
        p, q = q, [-v for v in r]
    def variations(vals):
        sig = [v > 0 for v in vals if v]
        return sum(a != b for a, b in zip(sig, sig[1:]))
    return len(g)-len(seq[-1]), tuple(map(variations, (
        [p[-1]*(-1)**(len(p)-1) for p in seq],
        [p[0] for p in seq],
        [p[-1] for p in seq])))

def dyadic(y):
    f, e = frexp(y)
    a = round(f*1024)
    if e >= 10:
        return a << (e-10), 0
    k = 10-e
    while k and not a % 2:
        a //= 2
        k -= 1
    return a, k

def separates(g, cuts):
    if len(cuts) != max(0, len(g)-2):
        return False
    for j, (a, k) in enumerate(cuts, 1):
        v = g[-1]
        for i, c in enumerate(reversed(g[:-1]), 1):
            v = (c << (k*i)) - a*v
        if (-v if j % 2 else v) <= 0:
            return False
    return True

def screen(g, cutbank):
    if any(v < 0 for v in g) or g[0] <= 0:
        sf, var = sturm(g)
        return sf, var
    for cuts in cutbank:
        if separates(g, cuts):
            return len(g)-1, None
    d = len(g)-1
    if d <= 1:
        cuts = ()
    else:
        roots = np.roots(np.array(g[::-1], dtype=float))
        if not all(isfinite(z.real) and z.real < 0 for z in roots):
            return sturm(g)
        y = sorted(-z.real for z in roots)
        cuts = tuple(dyadic(sqrt(a*b)) for a, b in zip(y, y[1:]))
        if any((a << l) >= (b << k)
               for (a,k),(b,l) in zip(cuts, cuts[1:])):
            return sturm(g)
    if separates(g, cuts):
        cutbank.append(cuts)
        return d, None
    return sturm(g)

def run(dim, marked):
    vlist = list(range(1, 1 << dim))
    dirs = list(marked) + [v for v in vlist if v not in marked]
    base = [6 if dim == 3 or v in marked else 2 for v in dirs]
    stride = [prod(base[:i]) for i in range(len(base))]
    nmax = sum(b-1 for b in base)
    total = prod(base)
    label = (dim, tuple(marked))
    # A maximal chain is determined by its distinct cover labels. The flag
    # h formula therefore bounds every H coefficient by 2^nmax * nmax!.
    bits = factorial(nmax).bit_length() + nmax + 1
    B = 1 << bits
    maskB = B-1

    perms = []
    for images in permutations(vlist, dim):
        image = [0]
        for a in images:
            if a in image:
                break
            image += [a ^ b for b in image]
        else:
            if {image[v] for v in marked} == set(marked):
                perms.append([dirs.index(image[v]) for v in dirs])
    assert len(perms) == (168 if dim == 3 else 576 if marked == (1,2,3) else 48)
    image_stride = np.asarray(stride, dtype=np.int32)[np.asarray(perms)]
    def lut(lo, hi):
        z = np.arange(prod(base[lo:hi]), dtype=np.int32)
        out = np.zeros((len(perms), len(z)), dtype=np.int32)
        for j in range(lo, hi):
            digit = z // (stride[j]//stride[lo]) % base[j]
            out += image_stride[:,j,None] * digit
        return out
    left, right = lut(0,3), lut(3,len(dirs))
    split = stride[3]
    orbit = np.full(total, -1, dtype=np.int32)
    reps = []
    for z in range(total):
        if orbit[z] < 0:
            orbit[left[:, z % split] + right[:, z // split]] = len(reps)
            reps.append(z)
    weights = np.bincount(orbit)
    del left, right, image_stride
    print("box", label, "vectors", total, "orbits", len(reps), flush=True)

    spans = [1] * (1 << len(dirs))
    ranks = [0] * len(spans)
    for m in range(1, len(spans)):
        bit = m & -m
        v = dirs[bit.bit_length()-1]
        sp = spans[m ^ bit]
        if not (sp >> v) & 1:
            sp |= sum(1 << (j ^ v) for j in range(1 << dim) if (sp >> j) & 1)
        spans[m] = sp
        ranks[m] = sp.bit_count().bit_length()-1

    def digits(z):
        return tuple(z//w % b for w,b in zip(stride,base))

    layers = [[] for _ in range(nmax+1)]
    parents = [[] for _ in layers]
    local = [0]*len(reps)
    rank, cyclic = [], []
    for o, z in enumerate(reps):
        s = digits(z)
        n = sum(s)
        local[o] = len(layers[n])
        layers[n].append(o)
        m = sum(1 << i for i, v in enumerate(s) if v)
        p = ranks[m]
        rank.append(p)
        coloops = [i for i,v in enumerate(s)
                   if v == 1 and ranks[m ^ (1 << i)] < p]
        cyclic.append(not coloops)
        if coloops:
            core = int(orbit[z - sum(stride[i] for i in coloops)])
            assert cyclic[core] and rank[core] == p-len(coloops)
        pred = Counter()
        for i, v in enumerate(s):
            if v:
                pred[local[int(orbit[z-stride[i]])]] += v
        parents[n].append(tuple(pred.items()))
    if dim == 3:
        sample = (3,1,2,2,1,1,2)
    else:
        sample = tuple(({marked[0]:4, marked[1]:1, marked[2]:3}.get(v, 0)
                        if v in marked else int(v in {3,5,6,7,8,9,10,12}))
                       for v in dirs)
    sample_id = int(orbit[sum(a*b for a,b in zip(sample,stride))])
    assert cyclic[sample_id]

    residual = [0]*len(reps)
    seen = {}
    banks = defaultdict(list)
    byrank = Counter()
    exceptions = Counter()
    for n, layer in enumerate(layers):
        source = defaultdict(dict)
        for j, o in enumerate(layer):
            if not cyclic[o]:
                continue
            d = n-rank[o]
            rhs = maskB << (bits*d)
            h, rem = divmod(residual[o] + (-rhs if d % 2 else rhs), maskB)
            assert rem == 0 and h > 0
            source[rank[o]][j] = h
            f = tuple((h >> (bits*i)) & maskB for i in range(max(d,1)))
            assert h >> (bits*len(f)) == 0 and f == f[::-1] and f[0] > 0
            g = []
            for i in range(max(0,d-1)//2+1):
                g.append(f[i] - sum(a*comb(d-1-2*l,i-l)
                                     for l,a in enumerate(g)))
            g = tuple(trim(g))
            key = d,g
            if key not in seen:
                sf,var = screen(g, banks[d,len(g)])
                if var is not None and (var[0]-var[1] != sf or g[0] <= 0):
                    print("APPARENT FAILURE", label, "directions", dirs,
                          "s", digits(reps[o]), "rank", d, "H", f,
                          "G", g, "squarefree degree", sf,
                          "variations(-inf,0,+inf)", var, flush=True)
                    return False
                seen[key] = sf
            if seen[key] != len(g)-1 or len(g)-1 != max(d-1,0)//2:
                exceptions[d] += int(weights[o])
            byrank[d] += int(weights[o])
            if o == sample_id:
                print("sample directions", dirs, "s", sample, "dual rank", d,
                      "H ascending through middle", f[:(len(f)+1)//2],
                      "gamma", g, "gamma Sturm (sf,variations)", sturm(g),
                      flush=True)

        # For inputs of fixed cardinality n and rank p, T(s) sums
        # binom(s,u)H_u. At size m>n it is sum_i s_i*T(s-e_i)/(m-n);
        # noncyclic intermediate states must NOT be removed.
        for p, values in source.items():
            prev = [values.get(j,0) for j in range(len(layer))]
            for m in range(n+1, nmax+1):
                gap = m-n
                nxt = []
                for o, pred in zip(layers[m], parents[m]):
                    t = sum(w*prev[j] for j,w in pred) // gap
                    nxt.append(t)
                    if t and cyclic[o]:
                        k = gap-rank[o]+p
                        assert k > 0
                        term = (t << (bits*(k+1))) - t
                        residual[o] += term if k % 2 else -term
                prev = nxt
    print("PASS", label, "cyclic vectors", sum(byrank.values()),
          "noncyclic reduced to cyclic cores", total-sum(byrank.values()),
          "distinct (rank,gamma)", len(seen), "max dual rank", max(byrank),
          "repeated or deficient gamma by rank", dict(exceptions),
          "cyclic counts by dual rank", sorted(byrank.items()), flush=True)
    return True

for dim, marked in [(3,()), (4,(1,2,3)), (4,(1,2,4))]:
    if not run(dim, marked):
        break
```
