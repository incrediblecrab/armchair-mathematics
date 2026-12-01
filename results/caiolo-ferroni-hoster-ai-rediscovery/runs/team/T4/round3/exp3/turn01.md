```python
from math import comb, gcd
from functools import reduce
from collections import Counter
import sympy as sp

def one_line(n, s):
    m = n - s
    def rk(a, b):
        i, j = s-a, m-b
        primal = min(3, i+j) if j else min(2, i)
        return a+b-3+primal
    flats = sorted((rk(a,b), a, b) for a in range(s+1) for b in range(m+1)
                   if (a == s or rk(a+1,b) > rk(a,b))
                   and (b == m or rk(a,b+1) > rk(a,b)))
    assert sum(k == 0 for k,a,b in flats) == 1
    aug = {}
    for k,a,b in flats:
        p = [int(k == 0)] + [0]*k
        for (i,j),(l,q) in aug.items():
            if i <= a and j <= b:
                gap = k-l
                assert gap > 0
                w = (-1)**(gap+1)*comb(a,i)*comb(b,j)
                for u,v in enumerate(q):
                    for z in range(gap+1):
                        p[u+z] += w*v
        aug[a,b] = k,p
    r = n-3
    H = [0]*(r+1)
    for (a,b),(k,q) in aug.items():
        w = (-1)**(r-k)*comb(s,a)*comb(m,b)
        for u,v in enumerate(q):
            H[r-k+u] += w*v
    assert H.pop() == 0 and H == H[::-1]
    rem = H[:]
    G = []
    for i in range((r-1)//2+1):
        c = rem[i]
        G.append(c)
        for j in range(r-2*i):
            rem[i+j] -= c*comb(r-1-2*i,j)
    assert not any(rem)
    return tuple(G), tuple(H)

def uniform_H(r, n):
    H = [comb(n-1,r-1)] + [0]*(r-1)
    e = [1]
    for j in range(r-1):
        w = comb(n,j)*comb(n-j-1,r-j-1)
        for i,v in enumerate(e):
            for z in range(1,r-j):
                H[i+z] += w*v
        e = [(k+1)*(e[k] if k<len(e) else 0)
             + (j+1-k)*(e[k-1] if k else 0) for k in range(j+1)]
    return tuple(H)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return p
    g = reduce(gcd, p, 0)
    return [v//g for v in p]

def negrem(a,b):
    a = a[:]
    while len(a) >= len(b):
        shift = len(a)-len(b)
        w = a[-1]*(1 if b[-1]>0 else -1)
        a = [v*abs(b[-1]) for v in a]
        for j,v in enumerate(b):
            a[j+shift] -= w*v
        a = primitive(a)
    return [-v for v in a]

def variations(values):
    signs = [v>0 for v in values if v]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(p):
    p = primitive(list(p))
    if not p:
        return ('zero polynomial',)
    z = 0
    while not p[0]:
        p.pop(0)
        z += 1
    seq = [p]
    if len(p)>1:
        seq.append(primitive([i*p[i] for i in range(1,len(p))]))
        while True:
            q = negrem(seq[-2],seq[-1])
            if not q:
                break
            seq.append(q)
        if len(seq[-1])>1:
            t = sp.Symbol('t')
            sq = sp.Poly.from_list(p[::-1],t).sqf_part()
            return ('repeat', z, len(p)-1, sturm(tuple(map(int,sq.all_coeffs()[::-1]))))
    v = (variations([a[-1]*(-1)**(len(a)-1) for a in seq]),
         variations([a[0] for a in seq]), variations([a[-1] for a in seq]))
    return (len(p)-1, z, v)

def histograms(n):
    def rec(s, budget, large):
        if s == 2:
            yield large
            return
        c = comb(s,2)
        for h in range(budget//c+1):
            yield from rec(s-1, budget-h*c, large+(s,)*h)
    yield from rec(n-1,comb(n,2),())

def obstruction(n, lines):
    if not lines:
        return None
    b = lines[0]
    if any(s-1 > n-b for s in lines[1:]):
        return 'two lines too large'
    if sum(comb(s-1,2) for s in lines[1:]) > comb(n-b,2):
        return 'pairs off largest line'
    h2 = comb(n,2)-sum(comb(s,2) for s in lines)
    if h2+len(lines)<n:
        return 'too few total lines'
    return None

for n in range(10,15):
    sizes = [0]+list(range(3,n))
    tab = {s:one_line(n,s) for s in sizes}
    assert tab[0][1] == uniform_H(n-3,n)
    assert tab[n-1][1] == uniform_H(n-3,n-1)
    base = tab[0][0]
    d = (n-4)//2
    delta = {s:tuple(x-y for x,y in zip(tab[s][0],base)) for s in sizes[1:]}
    stats, fail, examples = Counter(), Counter(), []
    expected = (d,0,(d,0,0))
    for lines in histograms(n):
        stats['pair-budget histograms'] += 1
        obs = obstruction(n,lines)
        if not obs:
            stats['pass geometric bounds'] += 1
        p = list(base)
        for s,h in Counter(lines).items():
            for i,v in enumerate(delta[s]):
                p[i] += h*v
        cert = sturm(p)
        if cert != expected:
            fail[obs or 'unresolved'] += 1
            if (not obs or len(examples)<2) and len(examples)<12:
                examples.append((lines,tuple(p),cert,obs))
    print("n",n,"uniform G",base,"near-pencil G",tab[n-1][0],flush=True)
    print("counts",dict(stats),"not full simple negative",dict(fail),"examples",examples,flush=True)
```

