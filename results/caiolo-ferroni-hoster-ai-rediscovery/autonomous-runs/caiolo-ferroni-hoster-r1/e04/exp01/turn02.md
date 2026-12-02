```python
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd

# Flag counts already computed from the 512 edge subsets of K_{3,3}.
seed = (1,9,36,72,57,180,198,396,24,117,234,468,165,522,576,1152)

@cache
def transitions(d):
    rows = []
    for s in range(1 << d):
        terms, bits = [], s
        while bits:
            b = bits & -bits
            p = ((s & (2*b-1)) | ((s & -(2*b)) >> 1)) & ((1 << (d-1))-1)
            terms.append((p, b.bit_length()))
            bits ^= b
        rows.append((s >> 1, s & 1, terms))
    return rows

@cache
def forward(word):
    if not word:
        return seed
    f = forward(word[:-1])
    q, keep = word[-1]
    d = 4+len(word)
    powers = [q**i for i in range(d+1)]
    return tuple((f[z] if keep or not apex else 0) +
                 sum(f[p]*powers[k] for p,k in terms)
                 for z,apex,terms in transitions(d))

B = 1 << 512
u = [1,1]
for j in range(2,14):
    u.append(u[-1]-B*u[-2])

def gamma_weights(r):
    out = []
    for s in range(1 << (r-1)):
        last, w, bits = 0, (-1)**(r+1+s.bit_count()), s
        while bits:
            b = bits & -bits
            j = b.bit_length()
            w *= u[j-last]
            last, bits = j, bits ^ b
        out.append(w*u[r-last-1])
    return tuple(out)

def gammas(r):
    n, m = r-5, (r-1)//2
    k = n//2
    @cache
    def backward(suffix):
        if not suffix:
            return gamma_weights(r)
        d = r-len(suffix)
        q, keep = suffix[0]
        powers = [q**i for i in range(d+1)]
        out = [0]*(1 << (d-1))
        for w,(z,apex,terms) in zip(backward(suffix[1:]),transitions(d),strict=True):
            if keep or not apex:
                out[z] += w
            for p,j in terms:
                out[p] += w*powers[j]
        return tuple(out)
    out = []
    for qs in [*combinations_with_replacement((2,4,16),n), (3,)*n]:
        for keep in product(range(2),repeat=n):
            word = tuple(zip(qs,keep))
            packed = sum(a*b for a,b in zip(forward(word[:k]),backward(word[k:]),strict=True))
            assert 0 < packed < B**(m+1)
            g = tuple((packed >> (512*j)) & (B-1) for j in range(m+1))
            assert min(g) > 0
            out.append(g)
    backward.cache_clear()
    return out

def signs(g, grid):
    out = [1]
    for p,q in grid:
        v, den = g[-1], 1
        for c in reversed(g[:-1]):
            den *= q
            v = p*v + den*c
        out.append((v>0)-(v<0))
    return tuple(out + [(-1)**(len(g)-1)])

def variations(s):
    v = [x for x in s if x]
    return sum(a != b for a,b in zip(v,v[1:]))

def grid_certificate(polys):
    m = len(polys[0])-1
    for parts in (2,4,8,16,32,64):
        grid = []
        for e in range(-12,15):
            for j in range(parts):
                p,q = -((parts+j) << max(0,e)), parts << max(0,-e)
                h = gcd(p,q)
                grid.append((p//h,q//h))
        profiles = {signs(g,grid) for g in polys}
        if all(variations(s) == m for s in profiles):
            break
    else:
        raise ArithmeticError("grid too coarse")
    # Keep one small rational grid per rank. An endpoint can be dropped
    # precisely when it is not a necessary sign change for any profile.
    active = list(range(len(grid)+2))
    def cost(i):
        p,q = grid[i-1]
        a = abs(p)
        odd = a//(a & -a)
        return (odd.bit_length(), max(a,q).bit_length(), odd)
    for i in sorted(active[1:-1],key=cost,reverse=True):
        at = active.index(i)
        def essential(s):
            if not s[i]:
                return False
            l, h = at-1, at+1
            while not s[active[l]]:
                l -= 1
            while not s[active[h]]:
                h += 1
            return s[active[l]] == s[active[h]] == -s[i]
        if not any(essential(s) for s in profiles):
            active.pop(at)
    compact = [grid[i-1] for i in active[1:-1]]
    final = {signs(g,compact) for g in polys}
    assert {variations(s) for s in final} == {m}
    return compact,len(final),m

for r in range(9,14):
    polys = gammas(r)
    grid,nprofiles,v = grid_certificate(polys)
    print("rank",r,"parameter choices",len(polys),"distinct gamma polynomials",len(set(polys)),
          "interior grid from zero",grid,"distinct sign profiles",nprofiles,
          "exact sign changes for every polynomial",v,flush=True)
```
