```python
import itertools as it
import time, math
from collections import defaultdict, Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

V = [(0,0,0),(1,0,0),(1,1,0),(1,1,1)]
def prim(v):
    g=math.gcd(*v)
    s=next(x for x in v if x)
    return tuple(x//(g if s>0 else -g) for x in v)
D=[prim([V[j][k]-V[i][k] for k in range(3)]) for i,j in it.combinations(range(4),2)]
D += [prim([2*(V[0][k]+V[j][k])-sum(v[k] for v in V) for k in range(3)]) for j in (1,2,3)]
D += [prim([4*v[k]-sum(w[k] for w in V) for k in range(3)]) for v in V]
tau=[sum(max(a,0) for a in (-x,x-y,y-z,z)) for x,y,z in D]
perms=list(it.permutations(range(3)))
tpl=[]
for perm in perms:
    q=[(0,0,0)]
    for j in perm:
        v=list(q[-1]); v[j]+=1; q.append(tuple(v))
    tpl.append(q)

def cross(a,b,p):
    return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])
def hull(points):
    ps=sorted(set(points))
    def half(seq):
        h=[]
        for p in seq:
            while len(h)>=2 and cross(h[-2],h[-1],p)<=0: h.pop()
            h.append(p)
        return h[:-1]
    return half(ps)+half(reversed(ps))
def edges(p): return zip(p,p[1:]+p[:1])
def area(p): return sum(x*w-y*z for (x,y),(z,w) in edges(p))/2
def clip(p,h,s):
    a,b,c=h; r=[]
    for A,B in edges(p):
        u=s*(a*A[0]+b*A[1]-c); v=s*(a*B[0]+b*B[1]-c)
        if u>=0:r.append(A)
        if u*v<0:r.append(tuple((u*y-v*x)/(u-v) for x,y in zip(A,B)))
    return r
def templates(d):
    k=next(k for k in range(3) if abs(d[k])==1)
    i,j=[i for i in range(3) if i!=k]
    def proj(v):return (d[k]*v[i]-d[i]*v[k],d[k]*v[j]-d[j]*v[k])
    polys=[hull(map(proj,q)) for q in tpl]
    square=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    cuts=set()
    for p in polys:
        for (x,y),(z,w) in edges(p):
            a,b=prim((y-w,z-x))
            hs=[a*x+b*y for x,y in square]
            for c in range(int(min(hs))+1,int(max(hs))):cuts.add((a,b,c))
    atoms=[square]
    for h in sorted(cuts):
        a,b,c=h; new=[]
        for p in atoms:
            vals=[a*x+b*y-c for x,y in p]
            if min(vals)<0<max(vals):new.extend([clip(p,h,1),clip(p,h,-1)])
            else:new.append(p)
        atoms=new
    weights=[area(p) for p in atoms]
    assert sum(weights)==1 and min(weights)>0
    centers=[tuple(sum(x)/len(p) for x in zip(*p)) for p in atoms]
    patterns=[]
    for p in polys:
        xs,ys=zip(*p); pattern=[]
        for i,j in it.product(range(min(xs),max(xs)),range(min(ys),max(ys))):
            for m,(x,y) in enumerate(centers):
                if all(cross(a,b,(i+x,j+y))>0 for a,b in edges(p)):pattern.append((i,j,m))
        assert sum(weights[m] for i,j,m in pattern)==area(p)
        patterns.append(pattern)
    return proj,weights,patterns
templates13=[templates(d) for d in D]
def mesh(n):
    cells=[]; octa=[]
    for p in it.product(range(n),repeat=3):
        for s,q in enumerate(tpl):
            vs=[tuple(x+y for x,y in zip(p,v)) for v in q]
            if all(x>=y>=z for x,y,z in vs):
                cells.append((p,s))
                octa.append(all(2*max(n-x,x-y,y-z,z)<=n for x,y,z in vs))
    assert len(cells)==n**3 and sum(octa)*2==n**3
    return cells,octa
def axes(n,cells):
    out=[]
    for t,(proj,weights,patterns) in enumerate(templates13):
        pid=[]; lookup={}; atom_to_fp=defaultdict(list)
        for p,s in cells:
            x,y=proj(p)
            h=tuple(sorted((x+i,y+j,m) for i,j,m in patterns[s]))
            if h not in lookup:
                j=lookup[h]=len(lookup)
                for atom in h:atom_to_fp[atom].append(j)
            pid.append(lookup[h])
        mass=defaultdict(F)
        for (_,_,m),hits in atom_to_fp.items():
            mass[tuple(hits)] += weights[m]*F(2,n*n*tau[t])
        assert sum(mass.values())==1
        out.append((pid,len(lookup),dict(mass)))
    return out

# Hall test: cell weights can charge each direction's footprint union at its
# RELATIVE shadow area. Returns the exact deficit, not a floating LP status.
def deficit(axis,w):
    pid,k,mass=axis
    den=math.lcm(*(x.denominator for x in it.chain(w,mass.values())))
    charge=[0]*k
    for j,x in zip(pid,w):charge[j]+=int(x*den)
    total=sum(charge); caps=[int(x*den) for x in mass.values()]
    src=k+len(caps); dst=src+1
    arcs=[(src,j,c) for j,c in enumerate(charge) if c]
    for a,(js,c) in enumerate(zip(mass,caps)):
        arcs.append((k+a,dst,c))
        arcs.extend((j,k+a,min(charge[j],c)) for j in js if charge[j])
    if max(c for _,_,c in arcs) >= 2**30 or total>=2**30:
        import networkx as nx
        G=nx.DiGraph()
        for u,v,c in arcs:G.add_edge(u,v,capacity=c)
        f=nx.maximum_flow_value(G,src,dst)
    else:
        u,v,c=zip(*arcs)
        G=coo_matrix((np.array(c,dtype='int64'),(u,v)),shape=(dst+1,dst+1)).tocsr()
        f=maximum_flow(G,src,dst).flow_value
    return F(total-int(f),den)

def lp(n,A,w0):
    # w is scaled by 3*n^3 so the octahedral trial has entries 1 and 2.
    # A tiny secondary objective would compromise the upper bound; solve the
    # unmodified packing problem, then independently check the rational loads.
    nc=len(w0); var=nc; ub=[]; rows=[]; cols=[]; vals=[]
    def ent(r,c,v):
        rows.append(r);cols.append(c);vals.append(v)
    for pid,k,mass in A:
        off=len(ub); ub.extend([0]*k)
        for t,j in enumerate(pid):ent(off+j,t,1.)
        for js,c in mass.items():
            r=len(ub);ub.append(float(c*3*n**3))
            for j in js:
                ent(r,var,1.);ent(off+j,var,-1.);var+=1
    mat=coo_matrix((vals,(rows,cols)),shape=(len(ub),var)).tocsr()
    res=linprog(np.r_[-np.ones(nc),np.zeros(var-nc)],A_ub=mat,b_ub=ub,
                bounds=(0,None),method='highs',options={'time_limit':30})
    if not res.success:return None,res.message
    w=[F(float(v)).limit_denominator(10000)/(3*n**3) for v in res.x[:nc]]
    return w,-res.fun/(3*n**3)

start=time.monotonic()
for n in [2,4,6,8,10,12,16]:
    if time.monotonic()-start>215:break
    C,O=mesh(n); A=axes(n,C)
    w0=[F(1+v,3*n**3) for v in O]
    ds=[deficit(ax,w0) for ax in A]
    print('n',n,'octahedral Hall deficits',[str(x) for x in ds],flush=True)
    if max(ds)==0:continue
    if n>8:continue
    w,obj=lp(n,A,w0)
    print('n',n,'fractional packing LP',obj,flush=True)
    if w is not None:
        den=math.lcm(*(x.denominator for x in w))
        print('rationalized total',sum(w),'common denominator bits',den.bit_length(),flush=True)
        if den.bit_length()<150:
            ds=[deficit(ax,w) for ax in A]
            print('rationalized deficits',list(map(str,ds)),'counts',
                  Counter(w).most_common(10),flush=True)
            if max(ds)==0 and sum(w)==F(1,2) and n<=4:
                print('exact numerator vector',den,[int(den*x) for x in w],flush=True)
```
