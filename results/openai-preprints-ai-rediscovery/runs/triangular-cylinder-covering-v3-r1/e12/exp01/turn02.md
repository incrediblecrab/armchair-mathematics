```python
from fractions import Fraction as F
from collections import defaultdict
from itertools import product, combinations
from math import sqrt
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

h = F(1,2)
def grid(ts, xs, ys):
    cells = []
    for (a,b),(l,r),(d,u) in product(zip(ts,ts[1:]),zip(xs,xs[1:]),zip(ys,ys[1:])):
        cells.append([(t,(1-t)*(i-h),t*(j-h))
                      for t,i,j in product((a,b),(l,r),(d,u))])
    return cells

def hull(points):
    ps = sorted(set(points))
    def half(seq):
        out = []
        for x,y in seq:
            while len(out)>=2:
                (a,b),(c,d) = out[-2:]
                if (c-a)*(y-b) > (d-b)*(x-a): break
                out.pop()
            out.append((x,y))
        return out
    return half(ps)[:-1]+half(reversed(ps))[:-1]

def footprint(cell,axis):
    if axis=='u': return hull([(t,y) for t,x,y in cell])
    if axis=='v': return hull([(t,x) for t,x,y in cell])
    p,q = axis
    return hull([(x-p*t,y-q*t) for t,x,y in cell])

# Exact vertical decomposition. Equal masks can be bought as a single atom.
def overlay(polys):
    lines = defaultdict(list)
    breaks = set()
    for i,poly in enumerate(polys):
        for (x,y),(X,Y) in zip(poly,poly[1:]+poly[:1]):
            breaks.update((x,X))
            if X==x: continue
            m = (Y-y)/(X-x)
            lines[m,y-m*x].append((min(x,X),max(x,X),1<<i))
    segments = [(m,b,min(e[0] for e in es),max(e[1] for e in es))
                for (m,b),es in lines.items()]
    for (m,b,l,r),(M,B,L,R) in combinations(segments,2):
        if m!=M and max(l,L)<min(r,R):
            x = (B-b)/(m-M)
            if max(l,L)<x<min(r,R): breaks.add(x)
    breaks = sorted(breaks)
    result = defaultdict(F)
    for l,r in zip(breaks,breaks[1:]):
        x = (l+r)/2
        events = []
        for (m,b),es in lines.items():
            flip = 0
            for L,R,bit in es:
                if L<x<R: flip ^= bit
            if flip: events.append((m*x+b,flip))
        mask = 0
        prev = F(0)
        for y,flip in sorted(events):
            if mask: result[mask] += (r-l)*(y-prev)
            mask ^= flip
            prev = y
        assert mask==0
    for i,poly in enumerate(polys):
        twice = sum(x*Y-X*y for (x,y),(X,Y) in zip(poly,poly[1:]+poly[:1]))
        assert 2*sum(v for k,v in result.items() if k>>i&1)==twice
    return result

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def model(cells,axes):
    n,k = len(cells),len(axes)
    prices = [0.]*(n*k)
    rows,cols,data = [],[],[]
    atoms = []
    row = 0
    for a,axis in enumerate(axes):
        # Divide all physical areas by J=|det(c,u,v)|. D=1, target=1/4.
        w = 1. if isinstance(axis,str) else 1/sqrt(float(h+axis[0]**2+axis[1]**2))
        at = overlay([footprint(cell,axis) for cell in cells])
        atoms.append(at)
        for mask,v in at.items():
            j = len(prices)
            prices.append(w*float(v))
            for i in bits(mask):
                rows.extend((row,row)); cols.extend((a*n+i,j)); data.extend((1,-1))
                row += 1
    N = len(prices)
    ub = coo_matrix((data,(rows,cols)),shape=(row,N)).tocsr()
    eq = coo_matrix((np.ones(n*k),(np.tile(np.arange(n),k),np.arange(n*k))),
                    shape=(n,N)).tocsr()
    return np.array(prices),ub,eq,atoms

def run(ts,xs,ys,axes):
    cells = grid(ts,xs,ys)
    n,k = len(cells),len(axes)
    cost,ub,eq,ats = model(cells,axes)
    bottom = sum(1<<i for i,cell in enumerate(cells) if max(t for t,x,y in cell)<=h)
    top = ((1<<n)-1)^bottom
    benchmark = sum(v for mask,v in ats[0].items() if mask&bottom)+sum(
                v for mask,v in ats[1].items() if mask&top)
    assert benchmark==F(1,4)
    lp = linprog(cost,A_ub=ub,b_ub=np.zeros(ub.shape[0]),A_eq=eq,b_eq=np.ones(n),
                 bounds=(0,1),method='highs')
    assert lp.success,lp.message
    print('cells',n,'atoms',[len(at) for at in ats],'LP/benchmark',round(4*lp.fun,10),flush=True)
    if lp.fun < .25-1e-9:
        res = milp(cost,integrality=np.r_[np.ones(n*k),np.zeros(len(cost)-n*k)],
                   bounds=Bounds(0,1),constraints=[
                       LinearConstraint(ub,-np.inf,0),LinearConstraint(eq,1,1)],
                   options={'time_limit':30.,'mip_rel_gap':0.})
        print('  MIP status',res.status,'lower, upper ratios',
              None if res.mip_dual_bound is None else 4*res.mip_dual_bound,
              1 if res.fun is None else min(1.,4*res.fun),flush=True)
        if res.fun is not None and res.fun<.25-1e-9:
            labels=np.argmax(res.x[:n*k].reshape(k,n),axis=0)
            paid=[sum(v for mask,v in at.items()
                      if any(labels[i]==a for i in bits(mask))) for a,at in enumerate(ats)]
            print('candidate labels',labels.tolist(),'exact chart areas',list(map(str,paid)))

def uniform(n): return [F(i,n) for i in range(n+1)]
menu = ['u','v',(F(5,8),F(3,8)),(-h,-h),(-h,h)]
for nt,nx,ny in [(2,2,2),(4,2,2),(4,3,3),(6,3,3)]:
    run(uniform(nt),uniform(nx),uniform(ny),menu)
```
