```python
# Exact Boolean transitions for a one-coordinate split. Use them to look for
# a common lower-bound certificate for the unrestricted roots, not just
# families invariant under the root stabilizer.
from collections import Counter, defaultdict
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# For a probe Y, N,D,E,U mean: no comparable member, a strict subset
# member, equality, or a strict superset member. These are disjoint by
# incomparability. Track these statuses and shattering for BOTH Y and Y^c.
N,D,E,U = range(4)
def swap(s):
    x,y,h,g = s
    return y,x,g,h
def sub(m):
    t = m
    while True:
        yield t
        if not t: break
        t = (t-1)&m

m = 5
M = (1<<m)-1
masks = list(range(M+1))
below = [sum(1<<z for z in sub(x) if z!=x) for x in masks]
above = [below[M^x] for x in masks]  # overwritten with uncomplemented bit indices
above = [sum(1<<z for z in masks if x&z==x and x!=z) for x in masks]
traceclasses = [[sum(1<<z for z in masks if z&x==t) for t in sub(x)] for x in masks]
base = set()
nstates = defaultdict(set)
num = 0
def enumerate_base(avail,B):
    global num
    num += 1
    st = [E if B>>x&1 else D if B&below[x] else U if B&above[x] else N for x in masks]
    sh = [int(all(B&c for c in cs)) for cs in traceclasses]
    counts = Counter((x.bit_count(),(st[x],st[M^x],sh[x],sh[M^x])) for x in masks)
    v = tuple(sorted(counts.items()))
    if v not in base:
        base.add(v)
        for k,s in counts:
            nstates[m,k].add(s)
    while avail:
        b = avail & -avail
        avail ^= b
        x = b.bit_length()-1
        enumerate_base(avail & ~(below[x]|above[x]),B|b)
enumerate_base((1<<32)-1,0)
print("exact bottom fibers, distinct histograms:",num,len(base),flush=True)

def split_status(l,h):
    if l in (D,E) and h in (E,U):
        return None   # a lower-slice member would be contained in an upper one
    z = E if l==E else D if l==D else U if l==U or h in (E,U) else N
    v = E if h==E else U if h==U else D if h==D or l in (D,E) else N
    return z,v
def allowed(n,k,x,y):
    # Shattering requires a full and an empty trace.
    if not (x in (E,U) and y in (D,E)): return (0,)
    if k<=1: return (1,)
    if 1<<k > comb(n,n//2): return (0,)
    return (0,1)

trans = {}
for n in range(6,10):
    for k in range(n):
        arcs = trans[n,k] = []
        for l,h in product(sorted(nstates[n-1,k]),repeat=2):
            a = split_status(l[0],h[0])
            b = split_status(l[1],h[1])
            if a is None or b is None: continue
            z,v = a
            zc,vc = b
            hz1 = l[2]&h[2]
            gc1 = l[3]&h[3]
            if hz1 not in allowed(n,k+1,v,zc) or gc1 not in allowed(n,n-k,vc,z):
                continue
            for hz,gc in product(allowed(n,k,z,vc),allowed(n,n-1-k,zc,v)):
                if hz < max(l[2],h[2]) or gc < max(l[3],h[3]): continue
                top0,top1 = (z,vc,hz,gc1),(v,zc,hz1,gc)
                arcs.append((l,h,top0,top1))
                nstates[n,k].add(top0)
                nstates[n,k+1].add(top1)
    print("dimension, split transitions:",n,sum(len(trans[n,k]) for k in range(n)),flush=True)

# All matrix entries are integers. State variables are probe probabilities;
# each group of transition variables describes a uniform distinguished tag.
rows = {}
rhs = []
rr,cc,dd = [],[],[]
names = []
def row(key,b=0):
    if key not in rows:
        rows[key] = len(rhs)
        rhs.append(b)
    else:
        assert rhs[rows[key]]==b
    return rows[key]
def col(name,items):
    j = len(names)
    names.append(name)
    for i,c in items:
        rr.append(i); cc.append(j); dd.append(c)
    return j
p = {}
for (n,k),states in sorted(nstates.items()):
    for s in sorted(states):
        p[n,k,s] = col(('p',n,k,s),[
            (row(('from',n,k,s)),comb(m,k) if n==m else n)
        ]+([(row(('to',n,k,s)),2)] if n<9 else []))
norm = row(('base',),1)
for idx,v in enumerate(sorted(base)):
    col(('base',idx),[(norm,1)]+[(row(('from',m,k,s)),-count) for (k,s),count in v])
for (n,k),arcs in sorted(trans.items()):
    for i,(l,h,z,v) in enumerate(arcs):
        col(('arc',n,k,i),[(row(('to',n-1,k,l)),-1),(row(('to',n-1,k,h)),-1),
                            (row(('from',n,k,z)),-(n-k)),(row(('from',n,k+1,v)),-(k+1))])
A = coo_matrix((dd,(rr,cc)),shape=(len(rhs),len(names))).tocsc()
A.sum_duplicates()
w = [252,224,189,144,84]
cost = np.zeros(len(names),dtype=np.int64)
for (n,k,s),j in p.items():
    if n==9:
        x,y,h,g = s
        c = (w[k]*h if k<=4 else 0)-252*(x==E)-42*(k==4 and h and x!=E and y!=E)
        cost[j] = comb(n,k)*c
print("integer LP dimensions:",A.shape,flush=True)
res = linprog(cost,A_eq=A,b_eq=rhs,bounds=(0,None),method='highs',
              options={'time_limit':125})
print("relaxation:",res.message,flush=True)
if res.success:
    print("numerical lower bound on 252D-42t:",res.fun,flush=True)
    stats = [0]*12
    for (n,k,s),j in p.items():
        if n!=9: continue
        x,y,h,g = s
        prob = res.x[j]*comb(n,k)
        if k<=4: stats[k] += h*prob
        stats[5] += (x==E)*prob
        stats[6] += (k==4 and h and x!=E and y!=E)*prob
    print("fractional h0..h4, size, t:",[str(Fraction(float(t)).limit_denominator(10000)) for t in stats[:7]],flush=True)
    # Check every column inequality and RHS for an exact, rational dual.
    # A negative relaxed optimum is NOT a family, and closes no root.
    if res.fun >= -1e-6:
        Ac = A.tocsc()
        for lim in (100,10000,1000000):
            dual = [Fraction(float(t)).limit_denominator(lim) for t in res.eqlin.marginals]
            bound = sum(b*t for b,t in zip(rhs,dual))
            bad = sum(sum(int(a)*dual[int(i)] for i,a in
                          zip(Ac.indices[Ac.indptr[j]:Ac.indptr[j+1]],Ac.data[Ac.indptr[j]:Ac.indptr[j+1]]))
                      > int(c) for j,c in enumerate(cost))
            print("exact dual: denominator limit, lower bound, violated columns:",lim,bound,bad,flush=True)
            if bound>=0 and not bad:
                print("CERTIFIED universal lower bound:",bound,flush=True)
                break
```
