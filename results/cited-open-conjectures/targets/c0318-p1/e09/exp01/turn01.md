```python
from functools import cache
from math import comb, factorial
from time import monotonic

def catalan(k):
    return comb(2*k, k)//(k+1)

def run(w, seconds):
    chords = [(i,j) for i in range(w) for j in range(i+2,w)]
    bit = {c: 1 << i for i,c in enumerate(chords)}

    # Triangulate the window plus one exterior apex. In each trace,
    # every exposed window vertex is joined to that apex, uniquely.
    @cache
    def triang(i,j):
        if j-i <= 1:
            return (0,)
        return tuple(a | b | bit.get((i,k),0) | bit.get((k,j),0)
                     for k in range(i+1,j)
                     for a in triang(i,k) for b in triang(k,j))

    all_masks = triang(0,w)
    assert len(set(all_masks)) == len(all_masks) == catalan(w-1)
    masks = sorted((m for m in all_masks if m), key=lambda m:(m.bit_count(),m))
    N = len(masks)
    K = w-2
    full = (1 << N)-1
    layers = [0]*(K+1)
    cols = [0]*len(chords)
    sizes = [m.bit_count() for m in masks]
    for i,m in enumerate(masks):
        layers[sizes[i]] |= 1 << i
        while m:
            b = m & -m
            cols[b.bit_length()-1] |= 1 << i
            m ^= b
    adj = []
    for m in masks:
        p = 0
        while m:
            b = m & -m
            p |= cols[b.bit_length()-1]
            m ^= b
        adj.append(p)

    # k trace chords remove k of the w-1 exposed intervals.
    # Columns: limiting objective, then polynomial coefficients in ascending degree.
    def row(k):
        r = w-1-k
        a = 15-w
        p = [r+1]
        factors = [(2*a+j,2) for j in range(r-1)]
        factors += [(a+j,1) for j in range(r+1,w)]
        for c,d in factors:
            p = [c*x+d*y for x,y in zip(p+[0],[0]+p)]
        assert len(p) == K+1
        return [(r+1)*2**r] + p

    W = [row(k) for k in range(K+1)]
    assert all(W[k][j] >= W[k+1][j] for k in range(K)
               for j in range(K+2))
    def hist(p):
        return [(p & layer).bit_count() for layer in layers]
    def objective(h):
        return [sum(a*b for a,b in zip(h,col)) for col in zip(*W)]

    ear = cols[chords.index((0,2))]
    target = objective(hist(ear))
    assert target[0] == 4**(w-2)
    for i,(a,b) in enumerate(chords):
        if b-a == 2:
            assert objective(hist(cols[i])) == target
    for n in (15,16,24):
        q = n-w
        scale = factorial(q-1)*factorial(q+w-1)//1
        lhs = sum(c*(n-15)**j for j,c in enumerate(target[1:]))
        assert lhs*factorial(2*q-1) == scale*catalan(n-3)
    print("w",w,"nonempty",N,"by chord count",hist(full)[1:],
          "ear histogram",hist(ear)[1:],"targets",target,flush=True)

    # A class of mutually chord-disjoint traces supplies at most one clique
    # member. Its shortest trace dominates every class member in every objective.
    coeffs = list(zip(*W))
    def fits(h):
        return all(sum(x*y for x,y in zip(h,c)) <= t
                   for c,t in zip(coeffs,target))

    start = monotonic()
    stats = dict(nodes=0,raw=0,color=0,first_done=0)
    chosen = []
    def visit(P,h):
        stats["nodes"] += 1
        if monotonic()-start > seconds:
            raise TimeoutError
        if not fits(h):
            return tuple(masks[i] for i in chosen)
        it = 0
        while P:
            if it % 8 == 0:
                if fits([x+y for x,y in zip(h,hist(P))]):
                    stats["raw"] += 1
                    return None
                u = h.copy()
                rem = P
                while rem:
                    D = rem
                    i = (D & -D).bit_length()-1
                    u[sizes[i]] += 1
                    while D:
                        b = D & -D
                        i = b.bit_length()-1
                        rem ^= b
                        D &= ~adj[i]
                if fits(u):
                    stats["color"] += 1
                    return None
            b = P & -P
            i = b.bit_length()-1
            P ^= b
            chosen.append(i)
            h[sizes[i]] += 1
            witness = visit(P & adj[i],h)
            h[sizes[i]] -= 1
            chosen.pop()
            if witness is not None:
                return witness
            if not chosen:
                stats["first_done"] += 1
            it += 1
        return None

    try:
        witness = visit(full,[0]*(K+1))
        if witness is None:
            print("CERTIFIED: all maxima equal targets",stats,flush=True)
        else:
            assert all(m & v for i,m in enumerate(witness) for v in witness[:i])
            h = [0]*(K+1)
            for m in witness:
                h[m.bit_count()] += 1
            result = objective(h)
            print("EXCESS objectives",[(i,x,target[i]) for i,x in enumerate(result)
                                        if x>target[i]],"hist",h,"masks",witness,flush=True)
            if result[0] > target[0]:
                n = 15
                while True:
                    q = n-w
                    count = sum(h[k]*(w-k)*factorial(2*q+w-3-k)//
                                (factorial(q-1)*factorial(q+w-1-k))
                                for k in range(1,K+1))
                    if count > catalan(n-3):
                        print("FINITE COUNTEREXAMPLE",n,count,catalan(n-3),flush=True)
                        break
                    n *= 2
    except TimeoutError:
        print("INCOMPLETE",stats,flush=True)

run(8,70)
run(9,205)
```
