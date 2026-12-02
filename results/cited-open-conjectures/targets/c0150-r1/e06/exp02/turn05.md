```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, gcd

# Find the sharp first-distinguishing-weight bound for the fixed P,Q
# over every pair of rooted contexts of orders 1..15, including unequal orders.
N, D = 15, 25
kids, size, tail, limb = [()], [1], [-1], [-1]
lo, hi = {1: 0}, {1: 1}
for n in range(2, N+1):
    lo[n] = len(kids)
    for s in range(1, n):
        for t in range(lo[n-s], hi[n-s]):
            lower = max(lo[s], kids[t][-1] if kids[t] else 0)
            for u in range(lower, hi[s]):
                kids.append(kids[t] + (u,))
                size.append(n)
                tail.append(t)
                limb.append(u)
    hi[n] = len(kids)
idx = {c:t for t,c in enumerate(kids)}
H = len(kids)
assert H == len(idx) == 141083

def hub(*children):
    return tuple(sorted(children))

@cache
def free(t):
    if not kids[t] or 2*size[limb[t]] < size[t]:
        return t
    u = limb[t]
    moved = idx[hub(*kids[u], tail[t])]
    return min(t,moved) if 2*size[u] == size[t] else free(moved)

@cache
def shape(t):
    return hub(*(shape(u) for u in kids[t]))

def code(t):
    return '(' + ''.join(sorted(code(u) for u in t)) + ')'

def parse(s):
    stack = []
    for ch in s:
        if ch == '(':
            stack.append([])
        else:
            assert ch == ')'
            t = idx[hub(*stack.pop())]
            if stack:
                stack[-1].append(t)
    assert not stack and code(shape(t)) == s
    return t

end3 = idx[(idx[(0,)],)]
mid3 = idx[(0,0)]
P, Q = (end3,idx[(0,0,0)]), (mid3,idx[(mid3,)])

def arithmetic(d, nmax):
    # No digit carries: each coefficient is bounded by the number
    # of weak compositions of its weight among nmax vertices.
    w = comb(d+nmax-1,nmax-1).bit_length()+1
    mask = (1 << ((d+1)*w))-1
    powers = [1 << (w*c) for c in range(d+1)]
    @cache
    def direct(t):
        v = powers
        for u in t:
            vu, su = direct(u)
            v = [(x*(su-y)) & mask for x,y in zip(v,vu)]
        return v, sum(v) & mask
    return w,mask,powers,direct

w,mask,powers,direct = arithmetic(D, N+7)
digit = (1 << w)-1
S = [direct(shape(free(t)))[1] for t in range(lo[N])]

def bundle_factors(bundle):
    v = [1]*(D+1)
    for u in bundle:
        row,s = direct(shape(u))
        v = [(x*(s-y)) & mask for x,y in zip(v,row)]
    return v

f,g = bundle_factors(P),bundle_factors(Q)
X,Y = [0]*H,[0]*H
B = [0]*H
for c in range(D+1):
    B[0] = powers[c]
    fc,gc = f[c],g[c]
    for t in range(H):
        if t:
            u = limb[t]
            B[t] = B[tail[t]]*(S[u]-B[u]) & mask
        x = B[t]
        X[t] += (x*fc) & mask
        Y[t] += (x*gc) & mask
del B,S
for t in range(0,H,3001):
    for pol,bundle in ((X,P),(Y,Q)):
        assert pol[t] == direct(hub(*shape(t),*(shape(u) for u in bundle)))[1]

def val(x):
    assert x
    return ((x & -x).bit_length()-1)//w

a,b = list(map(val,X)),list(map(val,Y))
delta = [u-v for u,v in zip(a,b)]
for i in range(H):
    X[i] >>= w*a[i]
    Y[i] >>= w*b[i]
y0 = [y & digit for y in Y]
groups = defaultdict(list)
for i,h in enumerate(delta):
    groups[h].append(i)

# Compare the ratios as Laurent series over Q (not a finite field).
# If normalized ratios first differ at coefficient k and have the same
# valuation h, the determinant first differs at b[i]+b[j]+h+k.
hist = Counter()
best = (-1,None,None)
max_normalized_index = -1

def consider(d,i,j):
    global best
    if d > best[0]:
        best = (d,i,j)

def add_within(counts, shift, sign):
    bins = sorted(counts.items())
    for i,(v,n) in enumerate(bins):
        if n > 1:
            hist[shift+2*v] += sign*comb(n,2)
        for u,m in bins[:i]:
            hist[shift+v+u] += sign*n*m

def refine(G,h,k,prev,den):
    global max_normalized_index
    max_normalized_index = max(max_normalized_index,k)
    parts = defaultdict(list)
    for i in G:
        assert k+max(a[i],b[i]) <= D, ("need more coefficients",k,i)
        num = den*((X[i] >> (w*k)) & digit)
        for j,r in enumerate(prev):
            num -= r*((Y[i] >> (w*(k-j))) & digit)
        d = den*y0[i]
        z = gcd(num,d)
        parts[num//z,d//z].append(i)
    if len(parts) > 1:
        counts = Counter(b[i] for i in G)
        add_within(counts,h+k,1)
        champion = None
        for part in parts.values():
            if len(part) > 1:
                add_within(Counter(b[i] for i in part),h+k,-1)
            cur = max(part,key=b.__getitem__)
            if champion is not None:
                consider(b[cur]+b[champion]+h+k,champion,cur)
            if champion is None or b[cur] > b[champion]:
                champion = cur
    for (num,d),part in parts.items():
        if len(part) > 1:
            newden = den*(d//gcd(d,den))
            newprev = [r*(newden//den) for r in prev]+[num*(newden//d)]
            refine(part,h,k+1,newprev,newden)

prior = []
for h,G in sorted(groups.items()):
    counts = Counter(b[i] for i in G)
    champion = max(G,key=b.__getitem__)
    for h0,counts0,champion0 in prior:
        for v,n in counts.items():
            for u,m in counts0.items():
                hist[u+v+h0] += n*m
        consider(b[champion]+b[champion0]+h0,champion0,champion)
    prior.append((h,counts,champion))
    if len(G) > 1:
        refine(G,h,0,[],1)

hist = +hist
assert sum(hist.values()) == comb(H,2) and max(hist) == best[0]
print("Pooled bundle swaps: exact first differing stable weight histogram:",sorted(hist.items()))
print("pairs:",sum(hist.values()),"ratio valuations:",{h:len(g) for h,g in groups.items()},
      "largest normalized ratio coefficient index needed:",max_normalized_index,flush=True)

def whole_witness(i,j):
    c,e = shape(i),shape(j)
    pp,qq = tuple(map(shape,P)),tuple(map(shape,Q))
    cp,cq = hub(*c,*pp),hub(*c,*qq)
    ep,eq = hub(*e,*pp),hub(*e,*qq)
    n = size[i]+size[j]+14
    ww,mm,_,solve = arithmetic(max(D,best[0]),n)
    x,y = solve(hub(*cp,eq))[1],solve(hub(*cq,ep))[1]
    assert (x-y-solve(cp)[1]*solve(eq)[1]+solve(cq)[1]*solve(ep)[1]) & mm == 0
    z = x^y
    assert z
    d = ((z & -z).bit_length()-1)//ww
    dd = (1 << ww)-1
    return n,code(c),code(e),d,(x >> (ww*d)) & dd,(y >> (ww*d)) & dd

v = whole_witness(best[1],best[2])
assert v[3] == best[0]
print("sharp witness (n,C,E,d,[q^d]before,[q^d]after):",v)
c = parse('((((((()))))((()()))()())())')
e = parse('(((((((((())(())())()))))())))')
print("first q=3 pooled bundle tie, independently separated over Z:",whole_witness(c,e))
```
