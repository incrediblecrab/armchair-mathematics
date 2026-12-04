```python
import itertools as it
import math
import time
from collections import defaultdict, Counter
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

V = [(0,0,0), (1,0,0), (1,1,0), (1,1,1)]
def primitive(v):
    g = math.gcd(*v)
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x//g for x in v)

D = [primitive([V[j][k]-V[i][k] for k in range(3)])
     for i,j in it.combinations(range(4),2)]
D += [primitive([2*(V[0][k]+V[j][k])-sum(v[k] for v in V) for k in range(3)])
      for j in (1,2,3)]
D += [primitive([4*v[k]-sum(w[k] for w in V) for k in range(3)]) for v in V]
tau = [sum(max(0,t) for t in (-x,x-y,y-z,z)) for x,y,z in D]

tpl = []
for perm in it.permutations(range(3)):
    q = [(0,0,0)]
    for j in perm:
        v = list(q[-1])
        v[j] += 1
        q.append(tuple(v))
    tpl.append(q)

def cross(a,b,p):
    return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])

def hull(points):
    ps = sorted(set(points))
    def half(seq):
        h = []
        for p in seq:
            while len(h)>=2 and cross(h[-2],h[-1],p)<=0:
                h.pop()
            h.append(p)
        return h[:-1]
    return half(ps)+half(reversed(ps))

def edges(p):
    return zip(p,p[1:]+p[:1])

def area(p):
    return F(sum(x*w-y*z for (x,y),(z,w) in edges(p)),2)

def clip(p,h,s):
    a,b,c = h
    r = []
    for A,B in edges(p):
        u = s*(a*A[0]+b*A[1]-c)
        v = s*(a*B[0]+b*B[1]-c)
        if u>=0:
            r.append(A)
        if u*v<0:
            r.append(tuple((u*y-v*x)/(u-v) for x,y in zip(A,B)))
    return r

def templates(d):
    k = next(k for k in range(3) if abs(d[k])==1)
    i,j = [t for t in range(3) if t!=k]
    # Freeze chart indices: the projection returned here must agree with the
    # one used to construct the templates, also after looping over offsets.
    def proj(v,i=i,j=j,k=k,d=d):
        return d[k]*v[i]-d[i]*v[k], d[k]*v[j]-d[j]*v[k]
    polys = [hull(map(proj,q)) for q in tpl]
    square = [(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    cuts = set()
    for p in polys:
        for (x,y),(z,w) in edges(p):
            a,b = primitive((y-w,z-x))
            hs = [a*x+b*y for x,y in square]
            for c in range(int(min(hs))+1,int(max(hs))):
                cuts.add((a,b,c))
    atoms = [square]
    for h in sorted(cuts):
        a,b,c = h
        new = []
        for p in atoms:
            vals = [a*x+b*y-c for x,y in p]
            if min(vals)<0<max(vals):
                new.extend((clip(p,h,1),clip(p,h,-1)))
            else:
                new.append(p)
        atoms = new
    weights = [area(p) for p in atoms]
    assert sum(weights)==1 and min(weights)>0
    centers = [tuple(sum(c)/len(p) for c in zip(*p)) for p in atoms]
    patterns = []
    for p in polys:
        xs,ys = zip(*p)
        pattern = []
        for dx,dy in it.product(range(min(xs),max(xs)),range(min(ys),max(ys))):
            for m,(x,y) in enumerate(centers):
                if all(cross(a,b,(dx+x,dy+y))>0 for a,b in edges(p)):
                    pattern.append((dx,dy,m))
        assert sum(weights[m] for _,_,m in pattern)==area(p)
        patterns.append(pattern)
    assert proj(d)==(0,0)
    return proj,weights,patterns

template13 = [templates(d) for d in D]

def mesh(n):
    cells,octa = [],[]
    for p in it.product(range(n),repeat=3):
        for s,q in enumerate(tpl):
            vs = [tuple(x+y for x,y in zip(p,v)) for v in q]
            if all(x>=y>=z for x,y,z in vs):
                cells.append((p,s))
                octa.append(all(2*max(n-x,x-y,y-z,z)<=n for x,y,z in vs))
    assert len(cells)==n**3 and sum(octa)*2==n**3
    return cells,octa

def axes(n,cells):
    out = []
    for t,(proj,weights,patterns) in enumerate(template13):
        pid,lookup,atom_to_fp = [],{},defaultdict(list)
        for p,s in cells:
            x,y = proj(p)
            h = tuple(sorted((x+i,y+j,m) for i,j,m in patterns[s]))
            if h not in lookup:
                j = lookup[h] = len(lookup)
                for atom in h:
                    atom_to_fp[atom].append(j)
            pid.append(lookup[h])
        mass = defaultdict(F)
        factor = F(2,n*n*tau[t])
        for (_,_,m),hits in atom_to_fp.items():
            mass[tuple(hits)] += weights[m]*factor
        assert sum(mass.values())==1,(n,D[t],sum(mass.values()))
        out.append((pid,len(lookup),dict(mass)))
    return out

def deficit(axis,w,B):
    pid,k,mass = axis
    charge = [0]*k
    for j,x in zip(pid,w):
        charge[j] += x
    caps = []
    for v in mass.values():
        u = v*B
        assert u.denominator==1
        caps.append(int(u))
    src = k+len(caps)
    dst = src+1
    arcs = [(src,j,c) for j,c in enumerate(charge) if c]
    for a,(js,c) in enumerate(zip(mass,caps)):
        arcs.append((k+a,dst,c))
        arcs.extend((j,k+a,min(charge[j],c)) for j in js if charge[j])
    assert max(sum(charge),max(caps))<2**30
    u,v,c = zip(*arcs)
    G = coo_matrix((np.array(c,dtype='int64'),(u,v)),
                   shape=(dst+1,dst+1)).tocsr()
    return sum(charge)-int(maximum_flow(G,src,dst).flow_value)

def certify(A,w,B,L):
    ds = [deficit(axis,w,B) for axis in A]
    # For any assignment, charge on assigned cells <= cost + unmatched
    # charge, in each direction. The relaxed union cost is on the 1/L grid.
    raw = F(sum(w)-sum(ds),B)
    rounded = F(math.ceil(raw*L),L)
    return raw,rounded,ds

def lp(A,n):
    nc = n**3
    var = nc
    ub,rows,cols,vals = [],[],[],[]
    def ent(r,c,v):
        rows.append(r); cols.append(c); vals.append(v)
    for pid,k,mass in A:
        off = len(ub)
        ub.extend([0]*k)
        for t,j in enumerate(pid):
            ent(off+j,t,1)
        for js,c in mass.items():
            r = len(ub)
            ub.append(float(c*3*nc))
            for j in js:
                ent(r,var,1); ent(off+j,var,-1)
                var += 1
    mat = coo_matrix((vals,(rows,cols)),shape=(len(ub),var)).tocsr()
    res = linprog(np.r_[-np.ones(nc),np.zeros(var-nc)],
                  A_ub=mat,b_ub=ub,bounds=(0,None),method='highs',
                  options={'time_limit':30})
    if not res.success:
        return None,res.message
    return res.x[:nc]/(3*nc),-res.fun/(3*nc)

start = time.monotonic()
for n in (2,4,6,8,10,12,16):
    if time.monotonic()-start>235:
        break
    C,O = mesh(n)
    A = axes(n,C)
    L = math.lcm(*(v.denominator for _,_,m in A for v in m.values()))
    B = math.lcm(L,3*n**3)
    w = [(1+int(o))*(B//(3*n**3)) for o in O]
    raw,rounded,ds = certify(A,w,B,L)
    print("mesh",n,"cost denominator",L,"octahedral deficits",
          [str(F(d,B)) for d in ds],"rounded bound",rounded,flush=True)
    if rounded>=F(1,2) or n>10:
        continue
    trial,opt = lp(A,n)
    print("fractional optimum (numeric)",opt,flush=True)
    if trial is None:
        continue
    B = L*max(1,2**27//L)
    w = [max(0,int(round(x*B))) for x in trial]
    raw,rounded,ds = certify(A,w,B,L)
    print("exact max-flow bound",raw,"after cost-grid rounding",rounded,
          "total deficiency",F(sum(ds),B),flush=True)
    if rounded>=F(1,2) and n<=4:
        small = [F(float(x)*3*n**3).limit_denominator(120)/(3*n**3) for x in trial]
        b = math.lcm(L,*(v.denominator for v in small))
        if b<2**30:
            nums = [int(x*b) for x in small]
            lo,hi,_ = certify(A,nums,b,L)
            if hi>=F(1,2):
                g = math.gcd(b,*nums)
                print("small witness",b//g,[x//g for x in nums],
                      "raw",lo,flush=True)
```
