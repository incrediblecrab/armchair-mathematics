```python
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
import random
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

q, n = sp.symbols("q n")
h = 1 + q + q**2 + q**3
v = h + q**4
t = (q**2 + 1)*(q**2 + q + 1)  # planes through a point
g = v*(q**2 + 1)                 # all planes
A = q**6*(n-h)
W1 = n*q**6
W2 = q**3*(n*h-g)
W3 = q**2*(n*t-(q+1)*g)
W13 = q**2*n*t
print("all-lines-spanned projective defect:", sp.factor(W1*W3-A*W13), flush=True)
assert sp.expand(W1*W3-A*W13-q**10*n*h) == 0

# A vector uses five base-4 digits a+omega*b, omega^2=omega+1.
lo = 0x155
def omega(x):
    a, b = x & lo, (x >> 1) & lo
    return b | ((a ^ b) << 1)
def orth(x, y):
    a, b = x & lo, (x >> 1) & lo
    c, d = y & lo, (y >> 1) & lo
    return not ((((a & c) ^ (b & d)).bit_count() & 1) or
                (((a & d) ^ (b & c) ^ (b & d)).bit_count() & 1))
norm = [min(x, omega(x), x ^ omega(x)) for x in range(1024)]
pts = sorted(set(norm) - {0})
idx = {x:i for i,x in enumerate(pts)}
P = len(pts)
line_id = {}
lines = []
pair = np.full((P,P), -1, dtype=np.int32)
for i,j in combinations(range(P), 2):
    if pair[i,j] >= 0:
        continue
    x,y = pts[i],pts[j]
    L = tuple(sorted(idx[norm[z]] for z in (x,y,x^y,x^omega(y),x^y^omega(y))))
    k = len(lines)
    lines.append(L)
    for a,b in combinations(L,2):
        pair[a,b] = pair[b,a] = k
lp = np.array(lines)
N = len(lp)
assert (P,N) == (341,5797)

# Index hyperplanes by normal points and planes by normal lines.
ort = np.array([[orth(x,y) for y in pts] for x in pts])
hp = np.array([np.flatnonzero(row) for row in ort])
fp = np.array([np.flatnonzero(ort[i] & ort[j]) for i,j in lp[:,:2]])
ii,jj = np.triu_indices(21,1)
fl = np.array([np.unique(pair[row[ii],row[jj]]) for row in fp])
def incidence(rows, width):
    m,k = rows.shape
    return csr_matrix((np.ones(m*k,dtype=np.int32), rows.ravel(),
                       np.arange(0,(m+1)*k,k,dtype=np.int32)),shape=(m,width))
LP,FP,HP,FL = (incidence(lp,P),incidence(fp,P),incidence(hp,P),incidence(fl,N))
PL,PF = LP.T.tocsr(),FP.T.tocsr()
assert fl.shape == (5797,21) and (FL != FL.T).nnz == 0

binary = np.array([(x & (lo << 1)) == 0 for x in pts],dtype=np.int32)
def binlabel(i):
    return sum(((pts[i] >> (2*j)) & 1) << j for j in range(5))
bl = sorted((tuple(sorted(binlabel(i) for i in L if binary[i])),
             tuple(i for i in L if not binary[i])) for L in lines if sum(binary[list(L)])==3)
extra = np.array([e for _,e in bl])
assert len(bl)==155 and len(set(extra.ravel()))==310
ALL = (1<<155)-1
def mask(js):
    return sum(1<<int(j) for j in js)

@lru_cache(maxsize=20000)
def assess(m):
    p = binary.copy()
    sel = [i for i in range(155) if (m>>i)&1]
    if sel:
        p[extra[sel].ravel()] = 1
    k = LP@p
    l = (k>=2).astype(np.int32)
    f = ((FL@l)>=2).astype(np.int32)
    h = ((PL@f)>=2).astype(np.int32)
    nf,nh = FP@p, HP@p
    ml = (k-1)*l
    mf = (1-nf+FL@ml)*f
    mh = (-1+nh-PF@ml+PL@mf)*h
    a = int(1-p.sum()+ml.sum()-mf.sum()+mh.sum())
    uf = (LP@h-1)*f
    ul = (1-FP@h+FL@uf)*l
    up = (-1+HP@h-PF@uf+PL@ul)*p
    local = (FL@(k*l)-nf)*f
    w1 = int(up.sum())
    w2 = int(ml.astype(np.int64)@ul)
    w3 = int(mf.astype(np.int64)@uf)
    w13 = int(local.astype(np.int64)@uf)
    b,c = w1+w2+w3-3*a,w13-w1-w3+a
    assert a>0 and b>0 and c>0
    above = f.astype(bool) & (local.astype(np.int64)*a > mf.astype(np.int64)*w1)
    mass = int(mf[above].astype(np.int64)@uf[above])
    return ((a,w1,w2,w3,w13), (int(p.sum()),int(l.sum()),int(f.sum()),int(h.sum())),
            Fraction(w1*w3,a*w13),Fraction(b*b,4*a*c),Fraction(mass,w3),int(above.sum()))

for m,Q in [(0,2),(ALL,4)]:
    w,counts,*_ = assess(m)
    expected = tuple(int(z.subs({q:Q,n:sum(Q**j for j in range(5))}))
                     for z in (A,W1,W2,W3,W13))
    assert w == expected
    print("PG endpoint",Q,w,counts,"normalized defect + 1",assess(m)[2])

rng = random.Random(730513)
seen = set()
best = [None,None,None]
neg = set()
groups = {}
def test(m,group):
    r = assess(m)
    seen.add(m)
    groups[group] = groups.get(group,0)+1
    for j,key in enumerate((r[2],r[3],-r[4])):
        if best[j] is None or key < best[j][0]:
            best[j] = key,m
    if r[2]<1:
        neg.add(m)
    return r
test(0,"endpoint")
test(ALL,"endpoint")
plane = [j for j,(L,_) in enumerate(bl) if max(L)<8]
assert len(plane)==7
for s in range(128):
    m = mask(plane[k] for k in range(7) if (s>>k)&1)
    test(m,"Fano plane")
    test(ALL^m,"Fano complement")
for cond in (lambda L:1 in L, lambda L:max(L)<16, lambda L:min(L)<8,
             lambda L:min(L)<4, lambda L:sum(x.bit_count()<=2 for x in L)>=2):
    pool = [j for j,(L,_) in enumerate(bl) if cond(L)]
    for _ in range(4):
        rng.shuffle(pool)
        m = 0
        for j in pool:
            m |= 1<<j
            test(m,"structured paths")
            test(ALL^m,"structured paths")
for _ in range(18):
    path = list(range(155))
    rng.shuffle(path)
    m = 0
    for j in path:
        m |= 1<<j
        test(m,"independent toggles")

# Exact comparisons; explore local minima of both target ratios and also
# seek states where planes violating the pointwise bound carry high weight.
for run in range(42):
    target = run%3
    if neg:
        target = 1
    if run%4==0 or neg:
        m = min(neg,key=lambda x:assess(x)[3]) if neg else best[target][1]
    else:
        m = mask(rng.sample(range(155),rng.randrange(1,155)))
    def score(r):
        return (r[2],r[3],-r[4])[target]
    for step in range(80):
        candidates = [m ^ mask(rng.sample(range(155),rng.choice((1,1,2,4,8))))
                      for _ in range(3)]
        nxt = min(candidates,key=lambda x:score(test(x,"local search")))
        if score(assess(nxt)) <= score(assess(m)) or step%11==10:
            m = nxt

print("distinct masks",len(seen),"negative defects",len(neg),"evaluations",groups)
for label,(_,m) in zip(("least W1 W3/(A W13)","least B^2/(4AC)","most weight above global"),best):
    w,counts,r1,r2,mass,above = assess(m)
    a,w1,w2,w3,w13 = w
    b,c = w1+w2+w3-3*a,w13-w1-w3+a
    print(label,"selected mask",hex(m),"flat counts",counts,"W tuple",w,
          "gamma",(a,b,c),"D",w1*w3-a*w13,"Delta",b*b-4*a*c,
          "ratios",(str(r1),str(r2)),"above planes",above,"mass",str(mass))
if neg:
    print("least discriminant ratio among negative defects:",hex(min(neg,key=lambda m:assess(m)[3])))
```
