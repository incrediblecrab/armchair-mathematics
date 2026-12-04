```python
from itertools import combinations, permutations, product
from collections import Counter
from math import comb, gcd
from functools import reduce
from pysat.solvers import Glucose4

# (a,b) represents a+b*phi, phi^2=phi+1.
Z, I, T, P, Q = (0,0), (1,0), (2,0), (0,1), (-1,1)
def add(x,y): return (x[0]+y[0], x[1]+y[1])
def sub(x,y): return (x[0]-y[0], x[1]-y[1])
def mul(x,y):
    a,b=x; c,d=y
    return (a*c+b*d, a*d+b*c+b*d)
def scale(k,x): return (k*x[0], k*x[1])
def dot(x,y): return reduce(add, map(mul,x,y), Z)
def cross(x,y):
    return tuple(sub(mul(x[(i+1)%3],y[(i+2)%3]),
                     mul(x[(i+2)%3],y[(i+1)%3])) for i in range(3))
def canonical(v):
    a,b=next(x for x in v if x!=Z)
    w=tuple(mul(x,(a+b,-b)) for x in v)
    g=reduce(gcd,(abs(k) for x in w for k in x))
    if next(x for x in w if x!=Z)[0]<0: g=-g
    return tuple((a//g,b//g) for a,b in w)

roots=set()
for k in range(4):
    for e in (-1,1):
        roots.add(tuple(scale(e,T) if i==k else Z for i in range(4)))
for e in product((-1,1),repeat=4):
    roots.add(tuple(scale(k,I) for k in e))
for p in permutations(range(4)):
    if sum(p[i]>p[j] for i,j in combinations(range(4),2))%2: continue
    for a,b,c in product((-1,1),repeat=3):
        v=(Z,scale(a,I),scale(b,P),scale(c,Q))
        roots.add(tuple(v[i] for i in p))
assert len(roots)==120 and all(dot(v,v)==(4,0) for v in roots)
V=sorted({canonical(v[1:]) for v in roots if any(x!=Z for x in v[1:])})
n=len(V); E=range(n); idx={v:i for i,v in enumerate(V)}
dual={canonical(cross(a,b)) for a,b in combinations(V,2)}
lines=sorted(tuple(i for i in E if dot(w,V[i])==Z) for w in dual)
assert sum(comb(len(f),2) for f in lines)==comb(n,2)
print("planes",n,"rank-two flats by size",sorted(Counter(map(len,lines)).items()),
      "independent triples",comb(n,3)-sum(comb(len(f),3) for f in lines),flush=True)

# Reflections with normal in h preserve h and the restricted arrangement.
gens=set()
for v in roots:
    if v[0]!=Z: continue
    a=v[1:]
    gens.add(tuple(idx[canonical(tuple(sub(scale(2,x),mul(dot(u,a),y))
                                       for x,y in zip(u,a)))] for u in V))
identity=tuple(E)
G={identity}; todo=[identity]
while todo:
    p=todo.pop()
    for q in gens:
        r=tuple(q[i] for i in p)
        if r not in G: G.add(r); todo.append(r)
reps=[i for i in E if i==min(p[i] for p in G)]
print("projective group",len(G),"singleton reps and orbit sizes",
      [(s,len({p[s] for p in G})) for s in reps],flush=True)

def bits(items): return sum(1<<i for i in items)
def search(s):
    C=[[],[]]
    nv=0
    for c in range(2):
        for i in E:
            if i==s: C[c].append(0)
            else: nv+=1; C[c].append(nv)
    cnf=[]
    for i in E:
        if i!=s: cnf.append([-C[0][i],-C[1][i]])
    for c in range(2): cnf.append([v for v in C[c] if v])
    witnesses=[[[] for i in E] for c in range(2)]
    for f in lines:
        if s in f:
            for i,j in permutations((i for i in f if i!=s),2):
                cnf.append([-C[0][i],-C[1][j]])
            continue
        if len(f)==2:
            for c in range(2): cnf.append([-C[c][i] for i in f])
            continue
        two=[]
        for c in range(2):
            nv+=1; k=nv; two.append(k)
            variables=[C[c][i] for i in f]
            # k iff at least two of these variables are true.
            for a,b in combinations(variables,2): cnf.append([-a,-b,k])
            for a in variables: cnf.append([-k]+[b for b in variables if b!=a])
            cnf.append([-k]+[C[1-c][i] for i in f])
            for i in f: witnesses[1-c][i].append(k)
        cnf.append([-two[0],-two[1]])
    for c in range(2):
        for i in E:
            if i!=s: cnf.append([-C[c][i]]+witnesses[c][i])

    stab=[p for p in G if p[s]==s]
    totals=Counter(); small=[]
    with Glucose4(bootstrap_with=cnf) as solver:
        while solver.solve():
            m=set(solver.get_model())
            R,B=({i for i in E if C[c][i] in m} for c in range(2))
            assert R.isdisjoint(B) and min(len(R),len(B))>=2
            assert all(dot(V[s],cross(V[i],V[j]))!=Z for i in R for j in B)
            for f in map(set,lines):
                counts=(int(s in f),len(R&f),len(B&f))
                assert sum(counts)<2 or 1 in counts
            for A,D in ((R,B),(B,R)):
                assert all(any(i in f and len(D.intersection(f))>=2
                               for f in lines) for i in A)
            orbit=set()
            for p in stab:
                a=bits(p[i] for i in R); b=bits(p[i] for i in B)
                orbit.update(((a,b),(b,a)))
            for a,b in sorted(orbit):
                clause=[]
                for c,d in enumerate((a,b)):
                    for i in E:
                        if i!=s: clause.append(-C[c][i] if d>>i&1 else C[c][i])
                solver.add_clause(clause)
            key=tuple(sorted((len(R),len(B))))
            totals[key,"orbits"]+=1
            totals[key,"ordered models"]+=len(orbit)
            if len(small)<24: small.append(min(orbit))
    print("singleton",s,"CNF vars/clauses",nv,len(cnf),"exhausted",
          sorted(totals.items()),"representative (red,blue) masks",small,flush=True)
for s in reps: search(s)
```
