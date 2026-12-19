```python
from itertools import product, permutations
from functools import reduce
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

# Test the all-k rational version of the same terminal transfer.
# Normalize palette mass to 1, let delta=1/(2k+1), marginal=(1-delta)/2.
# Pair distance is the mass of the symmetric difference. A path of length h
# requires distance <= h*delta (even), or 1-distance <= h*delta (odd).
def template(q, parity):
    joins = [(0,2)] if q == 3 else [(0,2),(0,3),(1,2),(1,3)]
    dest = (q-2,q-1)
    # Homogeneous coordinates: denominator, delta, incoming E,O, joins, outgoing distance.
    dim = 4+len(joins)
    unit = np.eye(dim+1,dtype=int)
    one,delta,E,O = unit[:4]
    z = unit[-1]
    signed = {(0,1):[(0,E),(1,O)], dest:[(0,z),(1,one-z)]}
    extra = [one-delta-z, E-2*delta, O-delta, E+O-one-2*delta]
    for j,(edge,b) in enumerate(zip(joins,parity)):
        h = unit[4+j]
        signed[edge] = [(b,h)]
        extra.append(h-(1 if b else 2)*delta)
    # Real odd cycles have length >=1+2*delta. A cycle using the virtual
    # outgoing edge imposes only the shortest-path overlap constraint, >=1.
    for r in range(3,q+1):
        for p in permutations(range(q),r):
            if p[0]!=min(p) or p[1]>p[-1]: continue
            edges = [tuple(sorted((p[i-1],p[i]))) for i in range(r)]
            for choice in product(*(signed[edge] for edge in edges)):
                if sum(b for b,h in choice)%2:
                    extra.append(sum(h for b,h in choice)-one-(0 if dest in edges else 2*delta))
    return joins,dest,dim,[tuple(map(int,a)) for a in extra]

def primitive(v):
    g=reduce(gcd,v)
    return tuple(a//g for a in v)

def vertices(dim,extra):
    # Start with delta in [0,1/3], z in [0,1], all real path bounds in [0,2].
    # Capping a normalized length at 2 affects neither cycles nor color constraints.
    V={}
    for b in product((0,1),repeat=dim):
        x=[3,b[0],*(6*t for t in b[1:-1]),3*b[-1]]
        V[primitive(x)] = sum(1<<(2*i+t) for i,t in enumerate(b))
    for j,row in enumerate(extra,2*dim):
        pts=list(V)
        val=[sum(a*b for a,b in zip(row,p)) for p in pts]
        pos=[i for i,v in enumerate(val) if v>0]
        neg=[i for i,v in enumerate(val) if v<0]
        bit=1<<j
        if not neg:
            for i,v in enumerate(val):
                if not v: V[pts[i]] |= bit
            continue
        masks=list(V.values())
        facets=[0]*j
        for i,m in enumerate(masks):
            while m:
                h=m&-m; m-=h
                facets[h.bit_length()-1] |= 1<<i
        W={p:(masks[i] | (0 if val[i] else bit)) for i,p in enumerate(pts) if val[i]>=0}
        cache={}
        for i in pos:
            for h in neg:
                m=masks[i]&masks[h]
                if m.bit_count()<dim-1: continue
                if m not in cache:
                    s=m; face=(1<<len(pts))-1
                    while s:
                        a=s&-s; s-=a
                        face &= facets[a.bit_length()-1]
                    cache[m]=face.bit_count()==2
                if cache[m]:
                    v=primitive(tuple(val[i]*b-val[h]*a for a,b in zip(pts[i],pts[h])))
                    W[v]=m|bit
        V=W
    return list(V)

def test(q,bits):
    joins,dest,dim,extra=template(q,bits)
    V=vertices(dim,extra)
    atoms=list(product((0,1),repeat=q))
    cut=lambda a,ij:a[ij[0]]^a[ij[1]]
    eq=np.array([[1]*len(atoms), *zip(*atoms), [cut(a,dest) for a in atoms]],dtype=int)
    links=[((0,1),0),((0,1),1)]+list(zip(joins,bits))
    ub=np.array([[cut(a,edge)^b for a in atoms] for edge,b in links],dtype=int)
    maxden=1
    for v in V:
        den,d=v[:2]
        rhs=np.array([2*den]+[den-d]*q+[2*v[-1]])
        lim=np.array([2*x for x in v[2:-1]])
        res=linprog(np.zeros(len(atoms)),A_ub=ub,b_ub=lim,A_eq=eq,b_eq=rhs,
                    bounds=(0,None),method="highs")
        if not res.success:
            print("relaxation not certified",q,bits,"vertex",v,"solver",res.message,flush=True)
            return
        f=[Fraction(float(x)).limit_denominator(10000) for x in res.x]
        mul=lcm(*(x.denominator for x in f))
        exact=np.array([int(mul*x) for x in f],dtype=object)
        assert min(exact)>=0 and all(eq@exact==rhs*mul) and all(ub@exact<=lim*mul)
        maxden=max(maxden,mul)
    print("verified",q,bits,"polytope vertices",len(V),"max extra witness denominator",maxden,flush=True)

for b in (0,1):
    test(3,(b,))
for a,b,c,d in product((0,1),repeat=4):
    if (a,b,c,d)==min((a,b,c,d),(b,a,d,c),(c,d,a,b),(d,c,b,a)):
        test(4,(a,b,c,d))
```
