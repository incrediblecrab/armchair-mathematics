```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as Q
from math import comb
import networkx as nx
from scipy.optimize import linprog

def m(s): return sum(1 << (int(c)-1) for c in s)
def lab(f): return ''.join(str(i+1) for i in range(8) if f>>i&1)
def sub(f,g): return f&g==f
E=255
pts=[1<<i for i in range(8)]
pairs=[17<<i for i in range(4)]
NB={x|y for x,y in combinations(pairs,2)}-{m('1357')}
def rank(f): return min(4,f.bit_count())-int(f in NB)
R={f:rank(f) for f in range(256)
   if all(rank(f|p)>rank(f) for p in pts if not f&p)}
L=[f for f in R if R[f]==2]
H=[f for f in R if R[f]==3]
T=m('1256')
four=set(map(m,'15 16 25 26'.split()))
two=set(map(m,'36 37'.split()))
b={l:4*(l in four)+2*(l in two) for l in L}
over={l:[f for f in H if sub(l,f)] for l in L}
inside={f:[l for l in L if sub(l,f)] for f in H}

def VP(c):
    v=12**3-sum(t**3 for t in c.values())
    p=comb(11,3)-sum(comb(t,3) for t in c.values())
    for l,t in b.items():
        k=len(over[l]); d=12+(k-1)*t-sum(c[f] for f in over[l])
        v+=(k-1)*t**3-3*d*t*t
        p+=(1-d)*comb(t,2)+(k-1)*comb(t,3)
    return v,p

# Under any trace extension, the two distinct plane closures for f,T
# impose c[f]+10 <= 12+h(f&T), by packing above their intersection.
# Likewise two marked lines in an old plane impose their summed heights.
cap={f:2+b.get(f&T,0) for f in H if f!=T}
base={f:(10 if f==T else max([0]+[b[l] for l in inside[f]]+
          [b[l]+b[k] for l,k in combinations(inside[f],2)]+
          [sum(b[l] for l in inside[f] if l&p) for p in pts if p&f]))
      for f in H}
assert all(base[f]<=cap[f] for f in cap)
choices=[]
for l in sorted(four):
    remaining=12+(len(over[l])-1)*4-sum(base[f] for f in over[l])
    assert 0<=remaining<=2
    choices.append([None]+[f for f in over[l] if f!=T and cap[f]-base[f]==2
                           and remaining==2])
groups={f for row in choices for f in row if f is not None}
for f in cap:
    for x in range(1,cap[f]-base[f]+1):
        cs=base.copy(); cs[f]+=x
        v,p=VP(cs); v0,p0=VP(base)
        assert v<v0
        # The only optional increments that lower P are full +2's
        # on height-four planes. A pencil admits at most one such increment.
        assert p-p0==(-4 if base[f]==4 and x==2 else 0)
        if p<p0 and f not in groups:
            assert any(12+(len(over[l])-1)*b[l]-sum(base[g] for g in over[l])<2
                       for l in inside[f])

# All possible incidence columns of a new direction above an old p:
# If it lies on an old line through p it has that line's column. Otherwise
# its incident old planes meet pairwise only in p; use maximal such cliques
# to relax the problem. A dual valid on these columns survives ALL extensions.
def universal_system(p):
    rows=[l for l in L if p&l and b[l]]+[f for f in H if f&p]
    oldcols=[tuple(int(sub(l,f)) for f in rows) for l in L if l&p]
    planes=[f for f in H if f&p]
    g=nx.Graph()
    g.add_nodes_from(planes)
    g.add_edges_from((f,k) for f,k in combinations(planes,2) if f&k==p)
    virtual=[tuple(int(f in clique) for f in rows) for clique in nx.find_cliques(g)]
    cols=sorted(set(oldcols+virtual))
    return rows,cols
systems={p:universal_system(p) for p in pts}

def obstruction(p,c):
    rows,cols=systems[p]
    d=[b[f] if R[f]==2 else c[f] for f in rows]
    res=linprog([-t for t in d],A_ub=cols,b_ub=[1]*len(cols),
                bounds=(0,None),method='highs')
    assert res.success
    rat=lambda x:Q(float(x)).limit_denominator(10000)
    y=list(map(rat,res.x))
    w=list(map(rat,-res.ineqlin.marginals))
    assert min(y)>=0 and min(w)>=0
    assert all(sum(a*q for a,q in zip(col,y))<=1 for col in cols)
    assert all(sum(q*col[i] for col,q in zip(cols,w))>=t for i,t in enumerate(d))
    val=sum(t*q for t,q in zip(d,y))
    assert val==sum(w)
    return (val,tuple((lab(f),str(q)) for f,q in zip(rows,y) if q)) if val>12 else None

counts=Counter()
proofs=Counter()
survivors=[]
for pick in product(*choices):
    c=base.copy()
    for f in pick:
        if f is not None: c[f]+=2
    if any(sum(c[f] for f in over[l])>12+(len(over[l])-1)*b[l] for l in L): continue
    v,p=VP(c)
    if v<=0 or p>=0: continue
    counts[v,p]+=1
    for u in pts:
        cert=obstruction(u,c)
        if cert:
            proofs[lab(u),cert]+=1
            break
    else:
        survivors.append((tuple(lab(f) for f in pick if f is not None),v,p))
print('All integral plane heights, fixed seed line heights and c1256=10; no original disjoint-packing filter.')
print('Base VP',VP(base),'pencil choices',[[lab(f) if f else '-' for f in row] for row in choices])
print('Coordinatewise reduced wrong-sign cores',dict(counts))
print('Universally obstructed',sum(proofs.values()),'survivors',survivors)
for (u,(val,y)),n in proofs.items(): print(n,'cores: point',u,'demand',str(val),'budget 12; dual',y)
```
