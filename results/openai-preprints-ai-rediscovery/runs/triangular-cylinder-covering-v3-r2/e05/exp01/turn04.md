```python
import itertools as it
import math
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

start = time.monotonic()

# In barycentric coordinates, split each lattice octahedron by coning its
# eight faces to its center. Unlike a fixed-diagonal split, this respects S4
# and all three opposite-edge half-cover seams. Coordinates below are doubled.
types = []
for k in (1, 2, 3):
    verts = [tuple(2*b for b in a) for a in it.product(range(2), repeat=4)
             if sum(a) == k]
    if k != 2:
        types.append((k, -1, -1, verts))
    else:
        for i,b in it.product(range(4), range(2)):
            types.append((k, i, b, [(1,1,1,1)]+[v for v in verts if v[i]==2*b]))

def cells(n):
    C, orbit, counts = [], {}, []
    for t,(k,i,b,_) in enumerate(types):
        N = n-k
        for x in range(N+1):
            for y in range(N-x+1):
                for z in range(N-x-y+1):
                    m = (x,y,z,N-x-y-z)
                    name = ((k,tuple(sorted(m))) if i<0 else
                            (k,b,m[i],tuple(sorted(m[:i]+m[i+1:]))))
                    if name not in orbit:
                        orbit[name] = len(orbit)
                        counts.append(0)
                    o = orbit[name]
                    counts[o] += 1
                    C.append((t,tuple(2*j for j in m),o))
    assert sum(1 if types[t][0]==2 else 2 for t,_,_ in C)==2*n**3
    return C,counts

def proj(t,a):
    if t==0: return (a[2],a[3])
    if t==1: return (a[0]-a[1],a[2]-a[3])
    return (a[1]-a[3],a[2]-a[3])

def cross(a,b,p):
    return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])

def hull(points):
    ps = sorted(set(points))
    def half(seq):
        h = []
        for p in seq:
            while len(h)>=2 and cross(h[-2],h[-1],p)<=0: h.pop()
            h.append(p)
        return h[:-1]
    return tuple(half(ps)+half(reversed(ps)))

def edges(p):
    return zip(p,p[1:]+p[:1])

def area(p):
    return F(sum(x*w-y*z for (x,y),(z,w) in edges(p)),2)

def clip(p,h,s):
    a,b,c = h
    r = []
    for A,B in edges(p):
        u,v = (s*(a*x+b*y-c) for x,y in (A,B))
        if u>=0: r.append(A)
        if u*v<0: r.append(tuple((u*y-v*x)/(u-v) for x,y in zip(A,B)))
    return r

def templates(t):
    ps = [hull(proj(t,v) for v in vs) for _,_,_,vs in types]
    sq = [(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    cuts = set()
    for p in ps:
        for (x,y),(z,w) in edges(p):
            a,b = y-w,z-x
            g = math.gcd(a,b)
            if a<0 or (a==0 and b<0): g=-g
            a,b = a//g,b//g
            vals = [a*x+b*y for x,y in sq]
            cuts.update((a,b,c) for c in range(int(min(vals))+1,int(max(vals))))
    atoms = [sq]
    for h in sorted(cuts):
        a,b,c = h
        new = []
        for p in atoms:
            vals = [a*x+b*y-c for x,y in p]
            if min(vals)<0<max(vals): new.extend((clip(p,h,-1),clip(p,h,1)))
            else: new.append(p)
        atoms = new
    weights = [area(p) for p in atoms]
    assert sum(weights)==1 and min(weights)>0
    centers = [tuple(sum(col)/len(p) for col in zip(*p)) for p in atoms]
    patterns = []
    for p in ps:
        xs,ys = zip(*p)
        pat = [(i,j,m) for i in range(min(xs),max(xs)) for j in range(min(ys),max(ys))
               for m,(x,y) in enumerate(centers)
               if all(cross(a,b,(i+x,j+y))>0 for a,b in edges(p))]
        assert sum(weights[m] for _,_,m in pat)==area(p)
        patterns.append(pat)
    return ps,weights,patterns

tpl = [templates(t) for t in range(3)]

def transforms(t):
    if t==0: return [(1,0,0,1),(0,1,1,0)]
    if t==1:
        return [(s,0,0,h) for s,h in it.product((-1,1),repeat=2)]+[
            (0,s,h,0) for s,h in it.product((-1,1),repeat=2)]
    e = [(1,0),(0,1),(0,0)]
    return [(e[i][0]-e[k][0],e[i][1]-e[k][1],
             e[j][0]-e[k][0],e[j][1]-e[k][1]) for i,j,k in it.permutations(range(3))]

def axis(n,C,t):
    ps,weights,patterns = tpl[t]
    maps = transforms(t)
    fps,groups,incident,loads = {},{},defaultdict(set),[]
    for s,m,o in C:
        x,y = proj(t,m)
        poly = tuple(sorted((x+i,y+j) for i,j in ps[s]))
        gid = fps.get(poly)
        if gid is None:
            canon = min(tuple(sorted((a*i+b*j,c*i+d*j) for i,j in poly))
                        for a,b,c,d in maps)
            if canon not in groups:
                groups[canon] = len(groups)
                loads.append(Counter())
            gid = fps[poly] = groups[canon]
            for i,j,h in patterns[s]: incident[x+i,y+j,h].add(gid)
        loads[gid][o] += 1
    # Regions grouped by incident footprint orbits are invariant up to null
    # boundaries. Distribute each allocated share equally among its incident
    # footprints from that orbit; symmetry gives equal receipts per footprint.
    den = math.lcm(*(w.denominator for w in weights))
    ws = [int(w*den) for w in weights]
    raw = Counter()
    for (_,_,h),hits in incident.items(): raw[tuple(sorted(hits))] += ws[h]
    total = (2,8,6)[t]*n*n*den
    assert sum(raw.values())==total
    return loads,{js:F(c,total) for js,c in raw.items()}

def solve(n,counts,A,prices,limit):
    unit = 6*n**3
    var = len(counts)
    ii,jj,vv,ub = [],[],[],[]
    def ent(i,j,v):
        ii.append(i); jj.append(j); vv.append(v)
    for (loads,mass),p in zip(A,prices):
        off = len(ub)
        ub.extend([0]*len(loads))
        for j,load in enumerate(loads):
            for o,a in load.items(): ent(off+j,o,a)
        for js,c in mass.items():
            r = len(ub)
            ub.append(float(c*p*unit))
            for j in js:
                ent(r,var,1); ent(off+j,var,-1)
                var += 1
    mat = coo_matrix((vv,(ii,jj)),shape=(len(ub),var)).tocsr()
    res = linprog(np.r_[-np.array(counts,dtype=float),np.zeros(var-len(counts))],
                  A_ub=mat,b_ub=ub,bounds=(0,None),method="highs",
                  options={"time_limit":limit})
    if not res.success: return None,res.message
    return res.x[:len(counts)]/unit,-res.fun/unit

def deficit(A,w,B,p):
    loads,mass = A
    charge = [sum(w[o]*a for o,a in row.items()) for row in loads]
    caps = [int(c*p*B) for c in mass.values()]  # rounding down is safe
    k = len(loads)
    src = k+len(caps); dst = src+1
    arcs = [(src,j,c) for j,c in enumerate(charge) if c]
    for i,(js,c) in enumerate(zip(mass,caps)):
        if c:
            arcs.append((k+i,dst,c))
            arcs.extend((j,k+i,min(charge[j],c)) for j in js if charge[j])
    assert sum(charge)<2**30
    u,v,h = zip(*arcs)
    G = coo_matrix((np.array(h,dtype=np.int64),(u,v)),shape=(dst+1,dst+1)).tocsr()
    return sum(charge)-int(maximum_flow(G,src,dst).flow_value)

def check(n,counts,A,prices,trial):
    # Use the elementary atom lattice, not the coarser lattice of the pooled LP.
    L = math.lcm(*[(w*p/((2,8,6)[t]*n*n)).denominator
                   for t,p in enumerate(prices) for w in tpl[t][1]])
    simple = [F(float(x)*6*n**3).limit_denominator(240)/(6*n**3) for x in trial]
    small = math.lcm(L,*(v.denominator for v in simple))
    B = small if small<2**28 else max(1,2**28//L)*L
    w = ([int(x*B) for x in simple] if small<2**28 else
         [max(0,int(round(x*B))) for x in trial])
    ds = [deficit(a,w,B,p) for a,p in zip(A,prices)]
    raw = F(sum(v*k for v,k in zip(w,counts))-sum(d*k for d,k in zip(ds,(6,3,4))),B)
    return raw,F(math.ceil(raw*L),L),[F(d,B) for d in ds],L

for n in (4,6,8,10,12,16,20,24,32):
    if time.monotonic()-start>232: break
    C,counts = cells(n)
    A = [axis(n,C,t) for t in range(3)]
    print("S4 mesh",n,"cells/orbits",(len(C),len(counts)),"quotient footprints/atoms",
          [(len(x),len(y)) for x,y in A],flush=True)
    for desc,prices in (("all metrics",(F(1),)*3),
                        ("regular metric",(F(1),F(140,99),F(60,49)))):
        left = 267-(time.monotonic()-start)
        if left<5: break
        trial,opt = solve(n,counts,A,prices,min(left,35))
        if trial is None:
            print(desc,opt,flush=True)
            continue
        raw,rnd,ds,L = check(n,counts,A,prices,trial)
        print(desc,"LP",opt,"exact raw",raw,"cost-grid bound",rnd,
              "deficits",list(map(str,ds)),"grid denominator",L,flush=True)
        if rnd>=F(1,2): break
```
