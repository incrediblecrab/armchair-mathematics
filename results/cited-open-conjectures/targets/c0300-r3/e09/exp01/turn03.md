```python
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm
from time import monotonic
import networkx as nx
import numpy as np
from scipy import sparse as sp
from scipy.optimize import linprog

# Form a triangle of three pieces. Each contributes one external port;
# its other two ports are matched to the preceding and following pieces.
# This allows three different internal trace laws to constrain the new triple.
modules, names, reflection = [], [], []

def add(name, g, T):
    g = g.copy()
    T = tuple(T)
    assert nx.is_connected(g) and max(dict(g.degree()).values()) <= 3
    assert not any(nx.triangles(g).values()) and all(g.degree(v) <= 2 for v in T)
    cap = g.copy()
    cap.add_edges_from([(-1, v) for v in T])
    assert nx.check_planarity(cap)[0], (name, T)
    autos = [a for a in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()
             if {a[v] for v in T} == set(T)]
    def canon(order):
        return min(tuple(a[v] for v in order) for a in autos)
    orders = sorted({canon(t) for t in permutations(T)})
    ix = {v:i for i,v in enumerate(sorted(g))}
    n = len(ix)
    adj = [sum(1<<ix[w] for w in g[v]) for v in sorted(g)]
    pm = sum(1<<ix[v] for v in T)
    full = (1<<n)-1
    sets = []
    def visit(avail, mask, blocked):
        if not avail:
            if (mask | blocked | pm) == full:
                sets.append(mask)
            return
        bit = avail & -avail
        rest = avail ^ bit
        visit(rest, mask, blocked)
        nb = adj[bit.bit_length()-1]
        visit(rest & ~nb, mask | bit, blocked | nb)
    visit(full,0,0)
    P = np.array([[(s>>i)&1 for s in sets] for i in range(n)], dtype=np.int8)
    interior = [ix[v] for v in sorted(g) if v not in T]
    off = len(modules)
    for t in orders:
        ports = P[[ix[v] for v in t]]
        tr = ports[0]+2*ports[1]+4*ports[2]
        E = np.vstack((np.arange(8)[:,None] == tr, ports)).astype(np.int8)
        U = -P[interior]
        modules.append((sp.csr_matrix(E),sp.csr_matrix(U),sets))
        names.append((name,t))
        reflection.append(off+orders.index(canon((t[0],t[2],t[1]))))

def gp(k):
    g = nx.Graph()
    for i in range(k):
        g.add_edges_from([(i,(i+1)%k),(i,k+i),(k+i,k+(i+2)%k)])
    return g

add("claw",nx.star_graph(3),(1,2,3))
add("C5a",nx.cycle_graph(5),(0,1,2))
add("C5b",nx.cycle_graph(5),(0,1,3))
cube = nx.cubical_graph()
t = tuple(cube[0])
cube.remove_node(0)
add("cube-v",cube,t)
d = nx.Graph([(0,4),(4,1),(0,5),(5,1),(0,2),(2,3),(3,1),(5,6)])
add("Dprime-a",d,(2,3,4))
add("Dprime-b",d,(2,3,6))
q = gp(7)
q.remove_node(9)
q.remove_edge(0,1)
add("Q",q,(1,2,11))
b = nx.cycle_graph(8)
b.add_edges_from([(0,4),(3,7),(1,8),(2,9),(8,10),(9,10)])
add("B+pentagon",b,(8,9,10))

states = [s for s in product(range(8),repeat=3)
          if all(not (s[i]&2 and s[(i+1)%3]&4) for i in range(3))]
N = len(states)
odd = np.array([(s[0]^s[1]^s[2])&1 for s in states],dtype=np.int8)
eg = np.zeros((34,N),dtype=np.int8)
eg[0] = 1
for j,s in enumerate(states):
    for i,t in enumerate(s):
        eg[1+11*i+t,j] = -1
eg = sp.csr_matrix(eg)
be = np.array([8]+([0]*8+[3]*3)*3,dtype=np.int64)

def rational(x):
    vals = [F(float(z)).limit_denominator(10**6) for z in x]
    d = lcm(*(z.denominator for z in vals))
    return d,[int(z*d) for z in vals]

def safe_vec(x,m):
    if (1+max(map(abs,x),default=0))*(m+1) >= 2**62:
        raise ArithmeticError("integer verification needs wider arithmetic")
    return np.array(x,dtype=np.int64)

def solve(abc):
    L = [modules[a] for a in abc]
    loc = sp.block_diag([m[0] for m in L],format="csr")
    width = loc.shape[1]
    loc = sp.vstack((sp.csr_matrix((1,width),dtype=np.int8),loc),format="csr")
    E = sp.hstack((eg,loc),format="csr")
    U = sp.block_diag([m[1] for m in L],format="csr")
    U = sp.hstack((sp.csr_matrix((U.shape[0],N),dtype=np.int8),U),format="csr")
    bu = np.full(U.shape[0],-3,dtype=np.int64)
    obj = np.r_[odd,np.zeros(width,dtype=np.int8)]
    r = linprog(-obj,A_eq=E,b_eq=be/8,A_ub=U,b_ub=bu/8,method="highs-ds")
    if not r.success:
        print("LP FLAG", [names[a] for a in abc],r.message,flush=True)
        raise ArithmeticError("flag is not a certificate")
    sel = np.flatnonzero(r.x>0)
    den,x = rational(r.x[sel])
    xx = safe_vec(x,8*(E.shape[1]+U.shape[0]))
    assert min(x)>=0 and max(den,1)<2**58
    assert np.array_equal(8*(E[:,sel]@xx),den*be)
    assert np.all(8*(U[:,sel]@xx)<=den*bu)
    value = F(int(obj[sel]@xx),den)
    e,y = rational(np.r_[-r.eqlin.marginals,-r.ineqlin.marginals])
    yy = safe_vec(y,16*(E.shape[0]+U.shape[0]))
    ye,yu = yy[:len(be)],yy[len(be):]
    assert np.all(yu>=0)
    assert np.all(E.T@ye+U.T@yu >= e*obj.astype(np.int64))
    assert F(int(be@ye+bu@yu),8*e)==value
    cert = ([(states[j],k) for j,k in zip(sel,x) if j<N],den)
    return value,cert

def canon3(a,b,c):
    x,y,z = reflection[a],reflection[b],reflection[c]
    return min((a,b,c),(b,c,a),(c,a,b),(x,z,y),(z,y,x),(y,x,z))

start = monotonic()
hist,near = Counter(),[]
best = None
m = len(modules)
print("ordered module types",m,"legal trace tuples",N,flush=True)
for abc in product(range(m),repeat=3):
    if canon3(*abc)!=abc:
        continue
    value,cert = solve(abc)
    hist[value] += 1
    if best is None or value<best:
        best,near = value,[]
    if value==best and len(near)<4:
        near.append(([names[a] for a in abc],cert))
    if value<F(1,8):
        print("CERTIFIED STRICT HIT",value,near[-1],flush=True)
        break
    if monotonic()-start>265:
        print("partial through",abc,flush=True)
        break
else:
    print("complete",flush=True)
print("exact maxima",{str(k):v for k,v in sorted(hist.items())},
      "minimum",best,"examples (ordered blocks, trace tuples and masses)",near)
```
