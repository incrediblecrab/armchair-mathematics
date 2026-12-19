```python
from collections import Counter
from itertools import permutations, product
from math import isqrt, lcm
from time import monotonic
import networkx as nx
import sympy as sp

# Fix the first permutation to the identity. Reversing either chain or
# exchanging the two chains preserves the rooted instance up to relabeling.
def representative(p):
    d = len(p)
    r = tuple(d-1-i for i in p)
    orbit = {p, p[::-1], r, r[::-1]}
    orbit.update(tuple(q.index(i) for i in range(d)) for q in list(orbit))
    return p == min(orbit)

def instance(p):
    d = len(p)
    full = (1 << d)-1
    V = {0, full}
    for q in (range(d), p):
        x = 0
        for i in q:
            x |= 1 << i
            V.update((x, x ^ full))
    V = sorted(V)
    ix = {x:j for j,x in enumerate(V)}
    E, axes = [], [0]*d
    down, inc = [0]*len(V), [0]*len(V)
    for j,x in enumerate(V):
        for i in range(d):
            y = x ^ (1 << i)
            if y < x and y in ix:
                b = 1 << len(E)
                k = ix[y]
                E.append((k,j,i))
                axes[i] |= b
                down[j] |= b
                inc[j] |= b
                inc[k] |= b
    return V,E,axes,down,inc

# Exact sums of radicals, with a sign filter. Low base-2^32 digits
# encode the coefficients of sqrt(s) over a common denominator; the
# high part is their linear combination of floor(2^128 sqrt(s)).
den = lcm(*range(1,6))**2
def split(k):
    t = max(i for i in range(1,isqrt(k)+1) if k % (i*i) == 0)
    return t, k//(t*t)
ks = {a*b for a in range(1,6) for b in range(1,6)}
basis = sorted({split(k)[1] for k in ks})
B = 1 << 32
H = B**len(basis)
w = {}
for k in ks:
    t,s = split(k)
    assert den % (s*t) == 0
    w[k] = den//(s*t) * (H*isqrt(s << 256) + B**basis.index(s))

def sign(z):
    # At d<=5 there are <=80 edges, each producing <=2 radical terms.
    # Even differences of two scores have coefficient 1-norm < 2^30.
    if z == 0:
        return 0
    assert abs(z) > (1 << 30)*H, "inconclusive radical sign filter"
    return 1 if z > 0 else -1

def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

def certificate(record):
    p,V,E,mask,ls = record
    G = nx.Graph()
    fresh = max(V)+1
    for b in bits(mask):
        j,k,i = E[b.bit_length()-1]
        x,y = V[j],V[k]
        if ls[i] == 1:
            G.add_edge(x,y)
        else:
            G.add_edges_from(((x,fresh),(fresh,y)))
            fresh += 1
    rad = nx.radius(G)
    assert nx.is_connected(G) and G.number_of_edges() >= len(G) and rad == sum(ls)
    hist = Counter(tuple(sorted((G.degree(x),G.degree(y)))) for x,y in G.edges)
    gap = sum(c/sp.sqrt(a*b) for (a,b),c in hist.items())-rad
    code = sum(c*w[a*b] for (a,b),c in hist.items())-rad*w[1]
    return code, (p, [(V[j],V[k]) for t,(j,k,i) in enumerate(E) if mask>>t & 1],
                  ls, len(G), G.number_of_edges(), rad, dict(hist), gap)

start = monotonic()
for d in range(2,6):
    stats = Counter()
    best = record = None
    finished = True
    for p in permutations(range(d)):
        if not representative(p):
            continue
        if monotonic()-start > 225:
            finished = False
            break
        stats["permutation_reps"] += 1
        V,E,axes,down,inc = instance(p)
        for S in range(1 << d):
            sel = [i for i in range(d) if S>>i & 1]
            other = [axes[i] for i in range(d) if not S>>i & 1]
            forced = sum(axes[i] for i in sel)
            mandatory = forced
            choices = []
            for par in down[1:]:
                opts = list(bits(par & ~forced))
                if par & forced:
                    opts.append(0)
                if len(opts) == 1:
                    mandatory |= opts[0]
                else:
                    choices.append(opts)
            for pick in product(*choices):
                mask = mandatory | sum(pick)
                if mask.bit_count() < len(V):
                    continue
                # Use the maximal possible selected-direction set. This
                # counts each thinning once and gives it every legal stretch.
                if any(axis & mask == axis for axis in other):
                    continue
                deg = [(edges & mask).bit_count() for edges in inc]
                score = -d*w[1]
                delta = [-w[1]]*d
                for b in bits(mask):
                    x,y,i = E[b.bit_length()-1]
                    a,c = deg[x],deg[y]
                    charge = w[a*c]
                    score += charge
                    if S >> i & 1:
                        delta[i] += w[2*a]+w[2*c]-charge
                ls = [1]*d
                for i in sel:
                    if sign(delta[i]) < 0:
                        ls[i] = 2
                        score += delta[i]
                stats["thinnings"] += 1
                stats[("negative","zero","positive")[sign(score)+1]] += 1
                stats["strict_stretch_gain"] += max(ls) == 2
                if max(deg) > 2:
                    stats["noncycle"] += 1
                    if best is None or sign(score-best) < 0:
                        best = score
                        record = (p,V,E,mask,tuple(ls))
        if best is not None and sign(best) < 0:
            finished = False
            break
    print("d",d,"completed",finished,dict(stats),flush=True)
    if record:
        code, cert = certificate(record)
        assert code == best
        print("best noncycle: (second permutation, retained mask-vertex edges, lengths,"
              " n, m, radius, degree-pair histogram, gap) =",cert,flush=True)
    if not finished:
        break
```
