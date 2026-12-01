```python
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
from time import monotonic

# Try a common interlacer specified without using any non-Boolean forest:
# remove the zero nearest 0 from the Boolean gamma polynomial. Bracket
# each remaining zero dyadically, and check both endpoints on every C.
def value_sign(g, z):
    a, b = -z.numerator, z.denominator
    shift = b.bit_length() - 1
    assert b == 1 << shift
    v = g[-1]
    for i, c in enumerate(reversed(g[:-1]), 1):
        v = a*v + (c << (i*shift))
    return (v > 0) - (v < 0)

def boolean_gamma(n):
    g = [1]
    for r in range(1, n):
        h = [0]*(r//2 + 1)
        for i,c in enumerate(g):
            h[i] += (i+1)*c
            if i+1 < len(h):
                h[i+1] += 2*(r-1-2*i)*c
        g = h
    return tuple(g)

def brackets(g, n):
    d = len(g)-1
    for res in (16, 64, 256):
        out = []
        last, s = Fraction(0), 1
        for e in range(-n-2, 2*n.bit_length()+3):
            scale = Fraction(2)**e / res
            for i in range(res, 2*res):
                z = i*scale
                v = value_sign(g,z)
                if v == 0:
                    continue
                if s != v:
                    a,b = last,z
                    for _ in range(26):
                        mid = (a+b)/2
                        w = value_sign(g,mid)
                        if not w:
                            a,b = (a+mid)/2,(b+mid)/2
                        elif w == s:
                            a = mid
                        else:
                            b = mid
                    assert value_sign(g,a)==s and value_sign(g,b)==v
                    out.append((a,b))
                last,s = z,v
        if len(out)==d:
            return out
    raise ArithmeticError(("Boolean isolation",n))

def profiles(n, full):
    # Encode a partition as the tuple of its non-singleton parts only.
    if full:
        def visit(rem,lo,p):
            yield p
            for a in range(lo,rem+1):
                yield from visit(rem-a,a,p+(a,))
        yield from visit(n,2,())
    else:
        S = {()}
        # Includes all possible forest types for an ordinary graph
        # supported on a vertex cover of size at most two.
        for a in range(2,n+1):
            S.add((a,))
            S.update((a,b) for b in range(a,n-a+1))
        # Also stress many nontrivial components, not only two hubs.
        for a in range(2,n+1):
            for k in range(1,n//a+1):
                S.add((a,)*k)
                if n-k*a>=2:
                    S.add(tuple(sorted((a,)*k+(n-k*a,))))
                for l in range(1,(n-k*a)//(a+1)+1):
                    S.add((a,)*k+(a+1,)*l)
        yield from sorted(S)

def calculator(n):
    d = (n-1)//2
    bits = (factorial(n)<<n).bit_length()+2
    B = 1<<bits
    masks = [(1<<(bits*(d+1-j)))-1 for j in range(d+1)]
    sums = {}
    for a in range(2,n+1):
        row = []
        v = 0
        for j,m in enumerate(masks):
            v = (v+pow(1+j*(1-B),a-1,m+1)) & m
            row.append(v)
        sums[a] = row
    one = [tuple((1+j)**k for j in range(d+1)) for k in range(n+1)]
    outer = [pow(1-B,k+1,masks[0]+1) for k in range(n+1)]
    tri = [[comb(n-1-2*i,j-i) for i in range(j)] for j in range(d+1)]
    @lru_cache(maxsize=48)
    def powers(a,k):
        if k==1:
            return sums[a]
        return [pow(v,k,m+1) for v,m in zip(sums[a],masks)]
    def get(p):
        singles = n-sum(p)
        w = one[singles]
        i = 0
        while i<len(p):
            k = 1
            while i+k<len(p) and p[i+k]==p[i]:
                k += 1
            row = powers(p[i],k)
            w = [(u*v)&m for u,v,m in zip(w,row,masks)]
            i += k
        v = (outer[singles+len(p)]*sum(c<<(bits*j) for j,c in enumerate(w))) & masks[0]
        g = []
        for row in tri:
            c = (v&(B-1))-sum(a*b for a,b in zip(row,g))
            assert c>0
            g.append(c)
            v >>= bits
        assert g[0]==1
        return tuple(g)
    return get

start = monotonic()
for n in list(range(9,30))+[32,36,46,54,64,76,90,106,124]:
    full = n<=36
    get = calculator(n)
    bg = boolean_gamma(n)
    assert get(()) == bg
    if n==9:
        assert get((2,3,4)) == (1,123,1391,2422,366)
    boxes = brackets(bg,n)
    bad_left = bad_box = count = 0
    example = None
    for p in profiles(n,full):
        count += 1
        if not p:
            continue
        g = get(p)
        for j,(a,b) in enumerate(boxes[1:],1):
            expected = (-1)**j
            if value_sign(g,a)!=expected:
                bad_left += 1
                bad_box += 1
                if example is None:
                    example = (p,j,str(a),str(b))
                break
        else:
            if any(value_sign(g,b)!=(-1)**j for j,(a,b) in enumerate(boxes[1:],1)):
                bad_box += 1
    print("rank",n,"exhaustive" if full else "structured","profiles",count,
          "miss rational cuts",bad_left,"miss Boolean brackets",bad_box,
          "first miss",example,"seconds",round(monotonic()-start,1),flush=True)
    if bad_left or monotonic()-start>175:
        break
```
