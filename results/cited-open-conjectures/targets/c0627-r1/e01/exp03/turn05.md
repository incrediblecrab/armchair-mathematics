```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from time import monotonic
import numpy as np
import networkx as nx
from scipy.optimize import Bounds, LinearConstraint, milp
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Prove a single scale-independent sufficient bound:
# if all base-9 profiles of length 76 have a 45-factor, write q=9t
# and round capacities down to multiples of t. The rounded base-9
# length is >= ceil((90t-5-15(t-1))/t) >= 76.
start = monotonic()
E = list(combinations(range(6), 2))
ei = {e:i for i,e in enumerate(E)}
V = np.array([[int(v in e) for e in E] for v in range(6)], int)
P = np.array([[ei[tuple(sorted((p[i],p[j])))] for i,j in E]
              for p in permutations(range(6))], int)
single, double = defaultdict(list), defaultdict(list)
for k, group, d in ((5,single,1),(10,double,2)):
    for es in combinations(range(15),k):
        u = np.zeros(15,np.uint8)
        u[list(es)] = 1
        deg = V@u
        if not np.any(deg%d):
            group[tuple(deg//d)].append(u)
pool = set()
for h,rows in single.items():
    for x in rows:
        for y in rows:
            if not np.any(x&y):
                pool.add((4*x+5*y).tobytes())
        for y in double[h]:
            for a in (2,3,4):
                pool.add((a*y+(9-2*a)*x).tobytes())
ir = [i for i,e in enumerate(E) if 5 not in e]
ou = [i for i,e in enumerate(E) if 5 in e]
a = np.zeros((3**10,15),np.int16)
a[:,ir] = (np.arange(3**10)[:,None]//(3**np.arange(10)))%3
a[:,ou] = (-(a@V[:5].T))%3
for z in a[a.sum(1)==15].astype(np.uint8):
    h = tuple((V@z)//3)
    pool.add((3*z).tobytes())
    for y in double[h]:
        pool.add((3*y+z).tobytes())
    for y in single[h]:
        pool.add((3*y+2*z).tobytes())
        pool.add((6*y+z).tobytes())

# Integer bitsets index verified witnesses dominated by each capacity.
T = [[0]*9 for _ in E]
N = 0
def addrows(rows):
    global N
    assert np.all(rows.sum(1)==45) and rows.max()<=8 and not np.any((rows@V.T)%9)
    for i in range(15):
        for k in range(9):
            b = np.packbits(rows[:,i]<=k,bitorder="little").tobytes()
            T[i][k] |= int.from_bytes(b,"little") << N
    N += len(rows)
addrows(np.frombuffer(b''.join(sorted(pool)),np.uint8).reshape(-1,15))
del pool
def matches(m):
    # Intersect tight coordinates first.
    b = -1
    for i in sorted(range(15),key=m.__getitem__):
        if m[i]==8:
            break
        b &= T[i][m[i]]
        if not b:
            break
    return b & T[0][8]

# Canonical ternary cells m_i in {3c_i,3c_i+1,3c_i+2}. First canonicalize
# the graph c_i=2, then canonicalize the graph c_i=1 under its stabilizer.
def lut(offset,n):
    t = np.zeros((len(P),1<<n),int)
    for mask in range(1,1<<n):
        bit=mask&-mask
        t[:,mask]=t[:,mask^bit] | (1<<P[:,offset+bit.bit_length()-1])
    return t
L7,L8 = lut(0,7),lut(7,8)
def img(mask):
    return L7[:,mask&127] | L8[:,mask>>7]
cells=[]
allorbits=0
labeled=0
for g in nx.graph_atlas_g():
    if len(g)!=6:
        continue
    high=sum(1<<ei[tuple(sorted(e))] for e in g.edges())
    aut=np.flatnonzero(img(high)==high)
    unused=32767^high
    low=unused
    while True:
        imgs=L7[aut,low&127] | L8[aut,low>>7]
        if low==int(imgs.min()):
            allorbits+=1
            labeled+=720//np.count_nonzero(imgs==low)
            lo=tuple(6 if high>>i&1 else 3 if low>>i&1 else 0 for i in range(15))
            if sum(lo)+30>=76 and not matches(lo):
                cells.append((lo,high,low))
        if not low:
            break
        low=(low-1)&unused
assert labeled==3**15
print("seed factors",N,"canonical ternary cells",allorbits,"labeled",labeled,
      "nontrivial cells at 76",len(cells),"seconds",round(monotonic()-start,2),flush=True)

A=np.block([[V,-9*np.eye(6,dtype=int)],[np.ones((1,15),int),np.zeros((1,6),int)]])
con=LinearConstraint(A,[0]*6+[45],[0]*6+[45])
H=np.array([h for h in product(range(5),repeat=6) if sum(h)==10],int)
rng=np.random.default_rng(763)
def exactcuts(m):
    hs=H[np.all(9*H<=V@m,axis=1)]
    cert=[]
    for c in product(range(3),repeat=6):
        if not len(hs):
            break
        w=sum(int(x)*(int(c[i]==2 and c[j]!=1)+int(c[j]==2 and c[i]!=1))
              for (i,j),x in zip(E,m))
        g=nx.Graph()
        g.add_nodes_from(v for v in range(6) if c[v]==0)
        g.add_edges_from((i,j) for (i,j),x in zip(E,m) if x and c[i]==c[j]==0)
        tau=np.zeros(len(hs),int)
        for K in nx.connected_components(g):
            b=sum(int(x) for (i,j),x in zip(E,m)
                  if (i in K and c[j]==2) or (j in K and c[i]==2))
            tau+=(hs[:,sorted(K)].sum(1)+b)%2
        ok=9*(hs@np.array([int(t==1)-int(t==2) for t in c]))+w>=tau
        if not np.all(ok):
            cert.append((''.join(map(str,c)),int((~ok).sum())))
            hs=hs[ok]
    return hs,cert
orbits_added=0
def learn(m):
    global orbits_added
    m=np.array(m,int)
    r=milp(np.r_[rng.random(15),np.zeros(6)],integrality=np.ones(21),
           bounds=Bounds(np.zeros(21),np.r_[m,(V@m)//9]),constraints=con,
           options={'time_limit':0.65})
    if r.x is None:
        hs,cert=exactcuts(m)
        if not len(hs):
            print("EXACT NO-FACTOR",m.tolist(),"length",int(m.sum()),
                  "nonoverflow tuples eliminated by cuts",cert,flush=True)
            return False
        d=9*hs[0]
        r=milp(np.zeros(15),integrality=np.ones(15),bounds=Bounds(np.zeros(15),m),
               constraints=LinearConstraint(V,d,d))
    x=np.rint(r.x[:15]).astype(int)
    assert np.all((0<=x)&(x<=m)) and x.sum()==45 and not np.any((V@x)%9)
    addrows(np.unique(x[P].astype(np.uint8),axis=0))
    orbits_added+=1
    return True

# Only 30 variables per cell, two unary increments per edge. A forbidden
# factor becomes a clause on just the coordinates exceeding the cell floor.
with ITotalizer(lits=list(range(-30,0)),ubound=29,top_id=30) as t:
    formula=t.cnf.clauses[:]+[[-(2*i+2),2*i+1] for i in range(15)]
    rhs=t.rhs[:]
bounds=[min(79,sum(lo)+30) for lo,_,_ in cells] # 79 from turn 3
bad={}
stats=Counter()
def cell(j,limit,seconds):
    lo,_,_=cells[j]
    hi=tuple(k+2 for k in lo)
    if matches(lo):
        bounds[j]=sum(lo)-1 if sum(lo)-1<76 else 75
        return
    deadline=min(start+245,monotonic()+seconds)
    with Solver(name='cadical153',bootstrap_with=formula) as s:
        active=matches(hi)
        def clause(b):
            # Lexicographically minimize residual requirements among matched
            # witnesses. Every intersection retains an actual verified factor.
            nonlocal active
            c=[]
            for i,k in enumerate(lo):
                bb=b&T[i][k]
                if bb:
                    b=bb
                    continue
                bb=b&T[i][k+1]
                d=1 if bb else 2
                if bb:
                    b=bb
                c.append((i,d))
            assert b
            s.add_clause([-(2*i+d) for i,d in c])
            dominated=active
            for i,d in c:
                dominated &= ~T[i][lo[i]+d-1]
            active ^= dominated
        # A few short clauses often settle a cell before any model is needed.
        for _ in range(8):
            if not active:
                break
            clause(active)
        for L in (79,77,76):
            if L<limit or bounds[j]<L:
                continue
            deficit=sum(hi)-L
            if deficit<0:
                bounds[j]=min(bounds[j],L-1)
                continue
            assume=[-rhs[deficit]] if deficit<30 else []
            while monotonic()<deadline:
                if not s.solve(assumptions=assume):
                    bounds[j]=L-1
                    break
                model=set(s.get_model())
                m=tuple(k+(2*i+1 in model)+(2*i+2 in model) for i,k in enumerate(lo))
                assert sum(m)>=L
                b=matches(m)
                if not b:
                    if not learn(m):
                        bad[j]=m
                        return
                    active=matches(hi)
                    b=matches(m)
                    assert b
                # Add several mutually non-subsumed cuts valid on this cell.
                for _ in range(6):
                    if not b:
                        break
                    clause(b)
                    b &= active
                stats['models']+=1
            else:
                return

# First cover all cells cheaply. Revisit only incomplete cells in descending
# order of their certified upper bound; retain results even if time expires.
cells.sort(key=lambda t:(-sum(t[0]),t[1],t[2]))
bounds=[min(79,sum(lo)+30) for lo,_,_ in cells]
for budget in (.10,.45,2.,10.):
    for j in sorted(range(len(cells)),key=lambda j:-bounds[j]):
        if monotonic()-start>=245:
            break
        if bounds[j]>=76 and j not in bad:
            cell(j,76,budget)
    print("pass",budget,"unresolved cells at lengths 79,77,76",
          [sum(b>=L for b in bounds) for L in (79,77,76)],
          "verified added orbits",orbits_added,"SAT models",stats['models'],
          "seconds",round(monotonic()-start,2),flush=True)
    if max(bounds,default=75)<76 or monotonic()-start>=245:
        break
U=max([75]+bounds)
print("certified global upper bound on no-factor base-9 length",U,
      "; bad profiles found",list(bad.values())[:3],flush=True)
for t in (1,3,9,27,81):
    lb=75+(10+t-1)//t
    print("q",9*t,"rounded length lower bound",lb,"guaranteed factor",lb>U)
print("all powers covered by rounding:",U<=75,"edge order",E,flush=True)
```
