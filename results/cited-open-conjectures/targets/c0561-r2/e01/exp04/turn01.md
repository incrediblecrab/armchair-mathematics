```python
from math import comb
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from time import monotonic

deadline = monotonic() + 235

def cover(b, c, m, s, t, x, y):
    mask = 0
    for j in (0, 1):
        r = m + j
        lo = max(x, r - y - (c - t))
        hi = min(x + b - s, r - y)
        if lo <= hi:
            mask |= ((1 << (hi + 1)) - (1 << lo)) << (j * (b + 1))
    return mask

def minimal(masks):
    out = []
    for z in sorted(set(masks), key=lambda k: (k.bit_count(), k)):
        if not any((p & z) == p for p in out):
            out.append(z)
    return tuple(out)

def solve(m, b, d):
    n, c, q, k = 2*m+1, 2*m+1-b, d+1, b+1
    bits = [(1 << h, 1 << (k+h)) for h in range(k)]
    weights = [(comb(b,h)*comb(c,m-h), comb(b,h)*comb(c,m+1-h))
               for h in range(k)]
    root = 0
    best, witness = 0, 0
    for h in range(k):
        for j in (0,1):
            u = m+j-h
            # One orbit is a product of two complete layers.
            if min(h,b-h) + min(u,c-u) <= d:
                bit = bits[h][j]
                root |= bit
                if weights[h][j] > best:
                    best, witness = weights[h][j], bit

    tests = []
    for s in range(max(0,q-c), min(q,b)+1):
        t = q-s
        holes = minimal(root & cover(b,c,m,s,t,x,y)
                        for x in range(s+1) for y in range(t+1))
        if holes != (0,):
            tests.append(holes)
    tests.sort(key=len)

    @lru_cache(maxsize=8192)
    def dp(a):
        # (value, selected letters), ending in non-L or L.
        non, low = (0,0), (-1,0)
        for (lb,ub),(lw,uw) in zip(bits,weights):
            prev = max(non,low)
            newnon = prev
            if a & ub:
                newnon = max(newnon, (non[0]+uw, non[1]|ub))
            low = (prev[0]+lw, prev[1]|lb) if a & lb else (-1,0)
            non = newnon
        return max(non,low)

    seen = set()
    def visit(a):
        nonlocal best,witness
        if a in seen:
            return
        seen.add(a)
        if len(seen) % 512 == 0 and monotonic() >= deadline:
            raise TimeoutError
        val,w = dp(a)
        if val <= best:
            return
        branches = None
        tries = 0
        for holes in tests:
            if not all(w & z for z in holes):
                continue
            children = []
            for z in minimal(a & z for z in holes):
                child = a ^ z
                ub = dp(child)[0]
                if ub > best:
                    children.append((ub,child))
            if not children:
                return
            score = (max(children)[0],len(children))
            if branches is None or score < branches[0]:
                branches = score,children
            tries += 1
            if tries == 3:
                break
        if branches is None:
            best,witness = val,w
            return
        for ub,child in sorted(branches[1],reverse=True):
            if ub > best:
                visit(child)

    visit(root)
    word = ''.join('L' if witness & lb else 'U' if witness & ub else '.'
                   for lb,ub in bits)
    assert 'LU' not in word
    assert sum(weights[h]['LU'.index(z)] for h,z in enumerate(word)
               if z != '.') == best
    cert = []
    for s in range(max(0,q-c),min(b,q)+1):
        t = q-s
        cert.append(next((x,y) for x in range(s+1) for y in range(t+1)
                         if not (witness & cover(b,c,m,s,t,x,y))))
    dp.cache_clear()
    return best, word, cert, len(seen)

def direct(n,b,d,word,expected):
    m,block = n//2,(1<<b)-1
    family = {a for a in range(1<<n)
              if (word[(a&block).bit_count()],a.bit_count()) in
                 (('L',m),('U',m+1))}
    assert len(family) == expected
    assert all((a | (1<<i)) not in family for a in family
               if a.bit_count()==m for i in range(n) if not a>>i&1)
    def shattered(p):
        return sum(len({a & S for a in family}) == 1<<p
                   for I in combinations(range(n),p)
                   for S in [sum(1<<i for i in I)])
    counts = [shattered(p) for p in range(d+2)]
    assert counts[-1] == 0
    return counts

closest = None
done = nodes = 0
try:
    for m in range(5,23):
        n = 2*m+1
        row = []
        for d in range(4,m):
            champ = None
            for b in range(1,m+1):
                if monotonic() >= deadline:
                    raise TimeoutError
                size,word,cert,visited = solve(m,b,d)
                done += 1
                nodes += visited
                den = comb(n,d)
                item = (Fraction(size,den),n,d,b,size,den,word,cert)
                if closest is None or item[0] > closest[0]:
                    closest = item
                if champ is None or size > champ[0]:
                    champ = size,b,word,cert
                if size > den:
                    print("COUNTEREXAMPLE ratio,n,d,b,size,bound,word,holes:",item,
                          flush=True)
                    raise SystemExit
            row.append(champ[0])
            if n == 11:
                print("Literal check n,d,b,word,shattered counts by size:",
                      n,d,champ[1],champ[2],
                      direct(n,champ[1],d,champ[2],champ[0]),flush=True)
        print("n",n,"exact maxima over b for d=4..m-1:",row,
              "last entry: bound,b,word",comb(n,m-1),champ[1],champ[2],
              flush=True)
except TimeoutError:
    print("Time stop; first unfinished slice m,b,d:",m,b,d)
print("Completed slices:",done,"visited nodes:",nodes)
print("Closest ratio,n,d,b,size,bound,word,holes in increasing s:",closest)
```
