```python
from collections import Counter
from functools import cache
from math import prod
import sympy as sp

# Independent flag count for the recorded two-offset example. Promote the
# offsets into the base; the remaining fiber has dimension s-2.
A, D, c1, c2 = 0x80, 0x1f, 0x10, 0x4
def directions(m):
    return [b for b in range(1,16) if m & (1 << (b-1))]
thick = sum(1 << (b + 16*i) for b in directions(A) for i in range(4))
thin = sum(1 << (b + 16*((c1>>(b-1))&1) + 32*((c2>>(b-1))&1))
           for b in directions(D))

# Enumerate subspaces of the 6-dimensional base as actual sets of vectors.
# For each subspace of a hyperplane take all possible single-coset extensions.
spaces = [1]
for n in range(6):
    half = 1 << n
    new = spaces.copy()
    for U in spaces:
        points = [p for p in range(half) if (U>>p)&1]
        rest = ((1<<half)-1) ^ U
        # The zero coset gives an extension too.
        new.append(U | (U<<half))
        while rest:
            p = (rest & -rest).bit_length()-1
            coset = sum(1<<(p^q) for q in points)
            rest ^= coset
            new.append(U | (coset<<half))
    spaces = new
assert len(set(spaces)) == len(spaces) == 2825
dim = {V:V.bit_count().bit_length()-1 for V in spaces}

@cache
def below(V):
    return tuple(U for U in spaces if not U & ~V)

@cache
def span(m):
    points = [0]
    while m:
        z = m & -m
        m ^= z
        p = z.bit_length()-1
        if p not in points:
            points += [p^q for q in points]
    return sum(1<<p for p in points)

@cache
def gaussian(n,k):
    if k==0 or k==n: return 1
    return gaussian(n-1,k-1) + (gaussian(n-1,k)<<k)

@cache
def types(A,D):
    ans = []
    for V in below(span(A|D)):
        a, d = A&V, D&V
        if span(a|d)!=V: continue
        if not a:
            ans.append((a,d,dim[V],None))
            continue
        # For a lower flat over V with vertical intersection W, the singleton
        # directions retained are precisely d intersected with ker(f), for
        # a linear map f: V -> fiber/W. Enumerate ker(f) literally.
        hist = Counter()
        for K in below(V):
            j = d&K
            if span(a|j)==V: hist[j,dim[V]-dim[K]] += 1
        byj = {}
        for (j,t),count in hist.items():
            byj.setdefault(j,[]).append((t,count))
        ans.extend((a,j,dim[V],tuple(terms)) for j,terms in byj.items())
    return tuple(ans)

@cache
def injections(t,n):
    return prod((1<<n)-(1<<i) for i in range(t)) if t<=n else 0

@cache
def flags(A,D,k):
    r = dim[span(A|D)] + k
    f = [0] * (1<<max(0,r-1))
    f[0] = 1
    for a,d,v,terms in types(A,D):
        for j in (range(k+1) if a else (0,)):
            ell = v+j
            if not 0 < ell < r: continue
            N = (gaussian(k,j)*sum(ct*injections(t,k-j) for t,ct in terms)
                 if a else 1)
            if not N: continue
            weight = 1<<(ell-1)
            for i,z in enumerate(flags(a,d,j)):
                f[weight+i] += N*z
    return tuple(f)

expected = {
    7:(628123860,97310970483,1711527168536,6425560409998,5154633508792,428687534031),
    9:(81545285806740,16958273756382027,443608965345703902,2906034953576285699,
       5495394474063427130,2602817673275572162,140865904383960561)
}
y = sp.Symbol("y")
for s in (7,9):
    r = s+4
    f = flags(thick,thin,s-2)
    assert f[1] == (1<<s)+5
    h = list(f)
    for i in range(r-1):
        bit = 1<<i
        for T in range(len(h)):
            if T&bit: h[T] -= h[T^bit]
    assert min(h)>=0 and sum(h)==f[-1]
    q = [0]*((r-1)//2+1)
    for T in range(1<<(r-2)):
        if not (T & (T<<1)):
            q[T.bit_count()] += h[(len(h)-1)^T]
    assert tuple(q)==expected[s]
    p = sp.Poly.from_list(q,gens=y,domain=sp.QQ)
    chain = p.sturm()
    def variations(signs):
        v = [t>0 for t in signs if t]
        return sum(a!=b for a,b in zip(v,v[1:]))
    vminus = variations([g.LC()*(-1)**g.degree() for g in chain])
    vzero = variations([g.TC() for g in chain])
    print("s",s,"atoms",f[1],"maximal flags",f[-1],"Q",tuple(q),
          "sqfree degree",p.sqf_part().degree(),"Sturm",(vminus,vzero),flush=True)
```
