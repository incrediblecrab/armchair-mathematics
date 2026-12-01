```python
from collections import Counter
from itertools import combinations, product
from math import comb, perm
from fractions import Fraction
import numpy as np

def spike_rank_table():
    cols = [((1 << i) ^ (63 if j else 0)) for i in range(6) for j in range(2)]
    ranks = []
    for m in range(4096):
        piv = [0]*6
        for j, v in enumerate(cols):
            if (m >> j) & 1:
                while v:
                    k = v.bit_length()-1
                    if piv[k]:
                        v ^= piv[k]
                    else:
                        piv[k] = v
                        break
        ranks.append(sum(bool(v) for v in piv))
    return ranks

B = spike_rank_table()
trans = [sum(1 << (2*i + ((s >> i) & 1)) for i in range(6))
         for s in range(64) if s.bit_count() % 2]
classes = [[m for m in trans if bool(m & 1) == contains] for contains in (True, False)]
assert list(map(len, classes)) == [16,16]
for h in trans:
    assert B[h] == 5
    assert all(B[h ^ (1 << j)] == (5 if h & (1 << j) else 6) for j in range(12))

def relaxed(u,v):
    a = B.copy()
    for h in classes[0][:u] + classes[1][:v]:
        a[h] = 6
    return a

legs = [3 << (2*i) for i in range(4)]
bad = {a|b for a,b in combinations(legs,2)} - {legs[2]|legs[3]}
V = [min(4,m.bit_count()) - int(m in bad) for m in range(256)]

def component(a,p):
    # A projection of a flat is a deletion flat if the opposite side does
    # not span the port, and a contraction flat otherwise.
    n = (len(a).bit_length()-1)-1
    N = 1 << n
    ins = [(m & ((1<<p)-1)) | ((m>>p) << (p+1)) for m in range(N)]
    d = [a[m] for m in ins]
    c = [a[m | (1<<p)]-1 for m in ins]
    typ = [-1]*N
    labels, supers, lookup = [], [], {}
    for m in reversed(range(N)):
        rem = (N-1)^m
        fd = fc = True
        t = rem
        while t:
            bit = t & -t
            fd &= d[m|bit] > d[m]
            fc &= c[m|bit] > c[m]
            t -= bit
        if not (fd or fc):
            continue
        label = (d[m], int(d[m] != c[m]), fd, fc)
        cnt = Counter()
        t = rem
        while t:
            j = typ[m|t]
            if j != -1:
                cnt[j] += 1
            t = (t-1) & rem
        row = tuple(sorted(cnt.items()))
        key = (label,row)
        if key not in lookup:
            lookup[key] = len(labels)
            labels.append(label)
            supers.append(row)
        typ[m] = lookup[key]
    return labels,supers,typ[0],n

def zeta(rows, a):
    out = a.copy()
    for i,row in enumerate(rows):
        for j,k in row:
            out[i] += a[j] if k == 1 else k*a[j]
    return out

def gamma(L,U):
    l,ls,lb,n = L
    u,us,ub,m = U
    rk = np.array([[a+b-s*t for b,t,_,_ in u] for a,s,_,_ in l])
    ok = np.array([[(fc if t else fd) and (gc if s else gd)
                    for b,t,gd,gc in u] for a,s,fd,fc in l], dtype=bool)
    r = int(rk[ok].max())
    # Kronecker evaluation. In Q^{-1}R, a chain contributes at most 2^r
    # in coefficient l1 norm. There are at most perm(n+m,r) maximal
    # flags, each with at most 2^(r+1) subchains.
    base = 1 << (perm(n+m,r).bit_length() + 2*r + 3)
    Q = [(-1)**j * sum(base**i for i in range(j+1)) for j in range(r+1)]
    H = np.zeros(rk.shape, dtype=object)
    I = [ok & (rk == j) for j in range(r+1)]
    for j in range(r+1):
        H[I[j]] = (-base)**(r-j)
    for j in range(r,0,-1):
        a = np.where(I[j],H,0)
        sums = zeta(us,zeta(ls,a).T).T
        for i in range(j):
            H[I[i]] -= Q[j-i]*sums[I[i]]
    value = int(H[lb,ub])
    h = []
    for _ in range(r):
        value,k = divmod(value,base)
        h.append(k)
    assert value == 0 and h == h[::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(g[j]*comb(r-1-2*j,i-j) for j in range(i)))
    assert all(k > 0 for k in g)
    return tuple(g)

P = [(0,0),(1,0),(0,1)]
S = [component(relaxed(*uv),0) for uv in P]
W = [component(V,p) for p in (0,4)]
VG = [[gamma(w,s) for s in S] for w in W]
SG = {}
for i in range(3):
    for j in range(i,3):
        SG[i,j] = SG[j,i] = gamma(S[i],S[j])
print("Single-relaxation masks (port = bit 0):",classes[0][0],classes[1][0])
print("Vamos A,C; base profiles 00,10,01:", VG)
print("Spike pair base evaluations:",{(i,j):SG[i,j] for i in range(3) for j in range(i,3)})

def lin(g,w):
    return tuple(sum(a*b for a,b in zip(w,col)) for col in zip(*g))

def weights(uv):
    u,v = uv
    return 1-u-v,u,v

def pairgamma(a,b):
    return lin([lin([SG[i,j] for j in range(3)],weights(b)) for i in range(3)],weights(a))

corners = list(product((0,16),repeat=2))
vpolys = [[lin(g,weights(c)) for c in corners] for g in VG]
spolys = [pairgamma(a,b) for a,b in product(corners,repeat=2)]
# Check interpolation far from the base profiles, directly on flats.
far = component(relaxed(16,16),0)
assert gamma(W[0],far) == vpolys[0][-1]
assert gamma(far,far) == spolys[-1]

def ev(g,t):
    # den(t)^degree times Gamma(-t)
    a,b = t.numerator,t.denominator
    return sum(k*(-a)**i*b**(len(g)-1-i) for i,k in enumerate(g))

def certify(gs,cuts):
    signs = [(-1)**i for i in range(1,len(cuts)+1)]
    margins = [min(g[0] for g in gs)]
    margins += [min(s*ev(g,t) for g in gs) for s,t in zip(signs,cuts)]
    margins += [min(g[-1] for g in gs)]
    return margins

vcuts = list(map(Fraction,("1/16","1/3","3")))
for name,gs in zip(("A","C"),vpolys):
    print("Vamos",name,"absolute cuts",vcuts,"signed minima incl. endpoints",certify(gs,vcuts))

def findcuts(gs):
    deg = len(gs[0])-1
    for height in (4,8,16,32,64,128):
        cand = sorted({Fraction(a,b) for a in range(1,height+1) for b in range(1,height+1)})
        cuts = []
        for t in cand:
            sign = (-1)**(len(cuts)+1)
            if all(sign*ev(g,t)>0 for g in gs):
                cuts.append(t)
                if len(cuts) == deg-1:
                    return cuts
    return None

for name,gs in [('Vamos both',vpolys[0]+vpolys[1]),('Spike pair',spolys)]:
    cuts = findcuts(gs)
    print(name,"common absolute cuts",cuts,
          "signed minima incl. endpoints",certify(gs,cuts) if cuts else None)
```
