```python
from functools import lru_cache
from itertools import combinations
from math import comb, gcd
from fractions import Fraction
from collections import Counter
import networkx as nx
import numpy as np
import sympy as sp
from scipy.linalg import eigvalsh

S = 1 << 72                 # detached and dressed z intervals
Q = 1 << 84                 # q isolation
D = 1 << 48                 # finite eigenvalue and gap intervals
x = sp.Symbol("x")

# Polynomials are descending integer coefficient tuples.
def trim(p):
    i = 0
    while i < len(p) and p[i] == 0:
        i += 1
    return tuple(p[i:])

def primitive(p):
    p = trim(p)
    if not p:
        return ()
    g = gcd(*p)
    return tuple(v // g for v in p)

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                c[i+j] += u*v
    return tuple(c)

def forest_cp(n, edges, deleted=None):
    adj = [0]*n
    for i,j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    @lru_cache(None)
    def rec(m):
        if not m:
            return (1,)
        comp = front = m & -m
        while front:
            u = front & -front
            front ^= u
            new = adj[u.bit_length()-1] & m & ~comp
            comp |= new
            front |= new
        if comp != m:
            return mul(rec(comp), rec(m ^ comp))
        if m & (m-1) == 0:
            return (1,0)
        left = m
        while left:
            u = left & -left
            left ^= u
            v = adj[u.bit_length()-1] & m
            if v & (v-1) == 0:
                a = rec(m ^ u) + (0,)
                b = (0,0) + rec(m ^ u ^ v)
                return tuple(s-t for s,t in zip(a,b))
        raise AssertionError("not a forest")

    mask = (1 << n)-1
    out = rec(mask if deleted is None else mask ^ (1 << deleted))
    rec.cache_clear()
    return out

def negrem(a,b):
    # Positive rescalings preserve the Sturm signs.
    b = b if b[0] > 0 else tuple(-v for v in b)
    h = len(b)
    while len(a) >= h:
        g = gcd(a[0], b[0])
        k,t = b[0]//g, a[0]//g
        a = primitive([k*a[i]-t*b[i] for i in range(1,h)] +
                      [k*v for v in a[h:]])
    return tuple(-v for v in a)

def chain(f):
    n = len(f)-1
    c = [f, primitive([(n-i)*v for i,v in enumerate(f[:-1])])]
    while len(c[-1]) > 1:
        r = negrem(c[-2], c[-1])
        assert r, "expected square-free input"
        c.append(r)
    return c

def changes(signs):
    last = cnt = 0
    for t in signs:
        if t:
            cnt += last != 0 and t != last
            last = t
    return cnt

def sign_at(f,a,b):
    if not a:
        v = f[-1]
    elif a == b:
        v = sum(f)
    else:
        v, w = f[0], b
        for c in f[1:]:
            v = v*a + c*w
            w *= b
    return (v > 0) - (v < 0)

def variation(c,a,b):
    g = gcd(a,b)
    a,b = a//g,b//g
    return changes(sign_at(f,a,b) for f in c)

def poly(f):
    return sp.Poly.from_list(list(f), x, domain=sp.ZZ)

def coeff(f):
    return tuple(map(int, f.all_coeffs()))

@lru_cache(None)
def spectrum(p):
    assert not any(p[1::2])
    f = list(p[::2])         # chi(x)=x^s F(x^2), F(0) nonzero
    while not f[-1]:
        f.pop()
    ans = []
    for fac,m in poly(f).sqf_list()[1]:
        c = chain(coeff(fac))
        vinf = changes((v[0]>0)-(v[0]<0) for v in c)
        ans.append((c,vinf,m))
    return ans

def eigen_cells(p, scale, guesses):
    spc = spectrum(p)
    @lru_cache(None)
    def above(i):
        assert i >= 0
        return sum(m*(variation(c,i*i,scale*scale)-v) for c,v,m in spc)
    ans = []
    for rank,guess in enumerate(guesses,1):
        if guess is None:
            l,r = 0,4*scale
            assert above(l) >= rank and above(r) < rank
        else:
            l = int(guess*scale)
            r = l+1
            step = 1
            while above(l) < rank:
                l -= step
                step *= 2
            step = 1
            while above(r) >= rank:
                r += step
                step *= 2
        while r-l > 1:
            mid = (l+r)//2
            if above(mid) >= rank:
                l = mid
            else:
                r = mid
        ans.append((l,r))
    return ans

def dressed_poly(h,p,f):
    # t=q^2: q^h [chi_H(q+1/q) - q chi_{H-a}(q+1/q)].
    out = [0]*(h+1)
    for pol,n,shift,sgn in [(p,h,0,1),(f,h-1,1,-1)]:
        for i in range(0,n+1,2):
            for j in range(n-i+1):
                out[shift+i//2+j] += sgn*pol[i]*comb(n-i,j)
    return trim(out[::-1])

@lru_cache(None)
def first_q(f):
    if sum(f) == 0:         # irreducible factor t-1
        assert len(f) == 2
        return None
    c = chain(f)
    v0 = variation(c,0,1)
    if v0 == variation(c,1,1):
        return None
    l,r = 0,Q
    while r-l > 1:
        mid = (l+r)//2
        if variation(c,mid*mid,Q*Q) < v0:
            r = mid
        else:
            l = mid
    assert 0 < l < r < Q
    return l,r

@lru_cache(None)
def dress(f):
    opts = []
    for a,_ in poly(f).factor_list()[1]:
        a = coeff(a)
        cell = first_q(a)
        if cell:
            opts.append((*cell,a))
    if not opts:
        return None
    opts.sort()
    l,r,a = opts[0]
    assert all(r <= t[0] for t in opts[1:])
    low = S*(r*r+Q*Q)//(r*Q)
    high = -(-S*(l*l+Q*Q)//(l*Q))
    return (low,high),a,(l,r)

def encode(g,u,parent):
    return tuple(sorted(encode(g,v,u) for v in g[u] if v != parent))

def edge_list(tree):
    e = []
    def visit(t,u):
        for child in t:
            v = len(e)+1
            e.append((u,v))
            visit(child,v)
    visit(tree,0)
    return e

@lru_cache(None)
def rho(p):
    return eigen_cells(p,S,[None])[0]

ends = []
enum = {}
for h in range(6,11):
    roots = set()
    for g in nx.nonisomorphic_trees(h):
        roots.update(encode(g,u,None) for u in g if g.degree(u) >= 2)
    start = len(ends)
    for key in sorted(roots):
        e = edge_list(key)
        p = forest_cp(h,e)
        f = forest_cp(h,e,0)
        result = dress(dressed_poly(h,p,f))
        if result is not None:
            z,fac,qi = result
            rad = rho(p)
            assert z[0] > max(2*S,rad[1])
            ends.append((h,e,rad,z,fac,qi))
    enum[h] = (len(roots),len(ends)-start)
print("rooted classes (eligible,dressed) by order:",enum,flush=True)

def mismatch(a,b):
    return max(0,a[0]-b[1],b[0]-a[1]), max(a[1]-b[0],b[1]-a[0])

pairs = []
for i,j in combinations(range(len(ends)),2):
    a,b = ends[i],ends[j]
    lo,hi = mismatch(a[2],b[2])
    if 50*lo < S:
        assert 50*hi < S, ("unresolved detached threshold",i,j)
        continue
    zl,zh = (0,0) if a[4] == b[4] else mismatch(a[3],b[3])
    pairs.append((zh,i,j,zl))
pairs.sort()
chosen = pairs[:64]
cut = chosen[-1][0]
print("qualifying pairs, exactly matched, cutoff/S, cutoff ties:",
      len(pairs),sum(p[0]==0 for p in pairs),cut,sum(p[0]==cut for p in pairs),
      "S =",S,flush=True)
if pairs[0][0] != 0:
    print("first mismatch upper vs all other lower:",pairs[0][0],min(t[3] for t in pairs[1:]))

def finite(n,e):
    p = forest_cp(n,e)
    a = np.zeros((n,n))
    for u,v in e:
        a[u,v] = a[v,u] = 1
    guesses = eigvalsh(a,subset_by_index=(n-2,n-1),check_finite=False)[::-1]
    (l1,h1),(l2,h2) = eigen_cells(p,D,guesses)
    return (l1-h2,h1-l2), (l1,h1,l2,h2)

@lru_cache(None)
def comets(n):
    rows = []
    for k in range((n-2)//2+1):
        ell = n-2*k
        e = [(i,i+1) for i in range(ell-1)]
        e += [(0,ell+i) for i in range(k)]
        e += [(ell-1,ell+k+i) for i in range(k)]
        gap,ev = finite(n,e)
        rows.append((gap,k,ev))
    winner = min(rows,key=lambda t:t[0][1])
    assert all(winner[0][1] < gap[0] for gap,k,_ in rows if k != winner[1])
    return winner,rows

def join(i,j,L):
    h,e = ends[i][:2]
    u,f = ends[j][:2]
    n = h+u+L-1
    path = [0]+list(range(h+u,n))+[h]
    return n,e+[(a+h,b+h) for a,b in f]+list(zip(path,path[1:]))

rows = []
outcomes = Counter()
for _,i,j,_ in chosen:
    for L in range(3,21):
        n = ends[i][0]+ends[j][0]+L-1
        if not 22 <= n <= 40:
            continue
        n,e = join(i,j,L)
        (cg,k,ce),allc = comets(n)
        tg,te = finite(n,e)
        rl,rh = Fraction(tg[0],cg[1]),Fraction(tg[1],cg[0])
        state = "loss" if rl>1 else "hit" if rh<1 else "unresolved"
        outcomes[state] += 1
        if state != "loss":
            print(state,i,j,L,ends[i][:2],ends[j][:2],"T",tg,te,
                  "all comet intervals",[(k,gap) for gap,k,_ in allc],flush=True)
        rows.append((rl,rh,i,j,L,n,k,tg,cg,te,ce))

def describe(tag,r):
    rl,rh,i,j,L,n,k,tg,cg,te,ce = r
    a,b = ends[i],ends[j]
    print(tag,"indices",i,j,"root 0 on each side",
          "\n A",a[1],"\n B",b[1],
          "\n detached cells and mismatch / S",a[2],b[2],mismatch(a[2],b[2]),
          "\n dressed cells / S",a[3],b[3],
          "dressed mismatch / S",(0,0) if a[4]==b[4] else mismatch(a[3],b[3]),
          "\n factors in q^2 (descending)",a[4],b[4],"q cells / Q",a[5],b[5],
          "\n L,n,k",L,n,k,"gT*D",tg,"gC*D",cg,
          "eigen cells T,C *D",te,ce,"\n ratio bounds",rl,rh,"approx",float(rl),float(rh))
    rr = sorted((t for t in rows if t[2:4]==(i,j)),key=lambda t:t[4])
    print(" (L, approx ratio) for these ends:",[(t[4],round(float(t[0]),6)) for t in rr])
    print(" certified optimum for these ends:",all(t==r or rh<t[0] for t in rr))

print("finite cases",dict(outcomes),"orders",sorted({r[5] for r in rows}),"D =",D,"Q =",Q)
closest = {(i,j) for z,i,j,_ in chosen if z==chosen[0][0]}
r = min((t for t in rows if t[2:4] in closest),key=lambda t:t[1])
describe("Closest dressed (best finite ratio among selected first-place ties)",r)
best = min(rows,key=lambda t:t[1])
if best != r:
    describe("Best finite ratio overall",best)
print("global finite ratio lower,upper:",min(t[0] for t in rows),best[1],
      "number not strictly separated from best:",sum(t[0]<=best[1] for t in rows))
```
