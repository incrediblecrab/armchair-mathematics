```python
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb
import sympy as s

y = s.symbols("y")
Y = s.Poly(y, y, domain=s.ZZ)
one = Y**0
R = s.Rational

levels = {1: [()]}
for h in range(2, 11):
    options = [(i, t) for i in range(1, h) for t in levels[i]]
    def gen(rem, start):
        if rem == 0:
            yield ()
        else:
            for j in range(start, len(options)):
                i, t = options[j]
                if i > rem:
                    break
                for u in gen(rem-i, j):
                    yield (t,) + u
    levels[h] = sorted(tuple(sorted(t)) for t in gen(h-1, 0))

@cache
def BE(t):
    e, v = one, 0*one
    for u in t:
        b0, e0 = BE(u)
        v, e = v*b0 + e*e0, e*b0
    return (one+Y)*e-Y*v, e

@cache
def roots(f):
    return [(lo, hi) for (lo, hi), m in f.intervals(eps=R(1, 2**40))
            if 0 < lo <= hi < 1]

groups = defaultdict(list)
for h in range(5, 11):
    for t in levels[h]:
        if len(t) < 2:
            continue
        B, E = BE(t)
        F = B-Y*E
        rr = sorted((lo, hi, f, j) for f, m in F.factor_list()[1]
                    for j, (lo, hi) in enumerate(roots(f)))
        assert rr and (len(rr) == 1 or rr[0][1] < rr[1][0])
        lo, hi, f, j = rr[0]
        groups[f, j].append((h, t))

pairs = [(a, b, f, j) for (f, j), ts in groups.items()
         for a, b in combinations(ts, 2) if a[0] != b[0]]
assert sum(map(len, groups.values())) == 715 and len(pairs) == 17

def enclosure(p, lo, hi):
    mid, rad = (lo+hi)/2, (hi-lo)/2
    coeff = list(reversed(p.all_coeffs()))
    err = sum(abs(sum(coeff[j]*comb(j,i)*mid**(j-i)
                      for j in range(i,len(coeff))))*rad**i
              for i in range(1,len(coeff)))
    v = p.eval(mid)
    return v-err, v+err

data = []
for (ha,a),(hb,b),f,j in pairs:
    l, u = roots(f)[j]
    idx = int(l*2**20)
    lo, hi = R(idx, 2**20), R(idx+1, 2**20)
    assert 0 < lo <= l <= u <= hi
    width = R(1,64)
    while True:
        Ms, Qs = [], []
        for t in (a,b):
            B,E = BE(t)
            F,q = B-Y*E, E-B
            assert F.rem(f).is_zero and not F.diff().rem(f).is_zero
            assert E.eval(0) == 1 and E.count_roots(0,hi) == 0
            low,high = enclosure(F.diff(),lo,hi+width)
            Ms.append(max(abs(low),abs(high)))
            Qs.append(enclosure(q,lo,hi+width)[0])
        if min(Qs)>0:
            break
        width /= 2
    assert min(Ms)>0 and hi+width < R(9,16)
    data.append((lo,hi,width,Qs[0]*Qs[1]/(Ms[0]*Ms[1])))

alpha = R(1)
while any(alpha**2 >= margin for _,_,_,margin in data):
    alpha /= 2
dstart = 1
while any(alpha**2 * hi**dstart > w**2 for _,hi,w,_ in data):
    dstart += 1
c = alpha/2

# At y0 the bridge determinant is negative. The two-root deletion
# has spectral radius below x(y0), so exactly one eigenvalue is higher.
# The same determinant stays negative through y0+alpha*z0**d:
# |F_A F_B| <= M_A M_B alpha² y0**d < q_A q_B y**d.
# Since -x'(y)>1/2 here, the gap exceeds c*z0**d.
def cutoffs(k):
    if any((k-1)*lo <= 1 for lo,_,_,_ in data):
        return None
    ds = []
    for ((ha,_),(hb,_),_,_), (lo,_,_,_) in zip(pairs,data):
        h = ha+hb
        d = max(dstart, 2*k+3-h, 1)
        while c**2*((k-1)*lo)**d * R(k-1)**(h-2*k-3) <= 1:
            d += 1
        ds.append(d)
    return ds

_,_,k,cuts = min((max(ds),sum(ds),k,ds) for k in range(3,25)
                 if (ds := cutoffs(k)) is not None)

def preorder(t):
    return str(len(t)) + ''.join(preorder(u) for u in t)

def tree_key(a,b,d):
    adj = []
    def add(t):
        v = len(adj)
        adj.append([])
        for u in t:
            w = add(u)
            adj[v].append(w)
            adj[w].append(v)
        return v
    v = add(a)
    for _ in range(d-1):
        w = add(())
        adj[v].append(w)
        adj[w].append(v)
        v = w
    w = add(b)
    adj[v].append(w)
    adj[w].append(v)
    def rooted(v,p):
        return '('+''.join(sorted(rooted(w,v) for w in adj[v] if w!=p))+')'
    return min(rooted(v,-1) for v in range(len(adj)))

# Different bridge presentations use different maximal degree-two
# segments; an alternative must contain the old segment in a head of
# order <=10. Thus every duplicate has both bridge lengths <=9.
classes = defaultdict(list)
for i, ((ha,a),(hb,b),_,_) in enumerate(pairs,1):
    for d in range(1,max(cuts[i-1],10)):
        classes[tree_key(a,b,d)].append((i,d))
dups = [v for v in classes.values() if len(v)>1]
finite = {key for key,v in classes.items() if any(d<cuts[i-1] for i,d in v)}
print("alpha, c, dstart, fixed k:", alpha,c,dstart,k)
print("minimum margin/alpha² >", (s.ceiling(1000*min(m for _,_,_,m in data)/alpha**2)-1), "/1000")
print("Rows: pair, preorder degrees A and B, floor(2^20*y0), width, first tail d")
for i,(((ha,a),(hb,b),_,_),(lo,hi,w,_),d) in enumerate(zip(pairs,data,cuts),1):
    print(i,preorder(a),preorder(b),int(lo*2**20),w,d)
print("All duplicate classes (pair,d):",dups)
print("Finite representations and distinct finite trees:",sum(d-1 for d in cuts),len(finite))
```
