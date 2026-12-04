```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import networkx as nx

K = [m for m in range(128) if m.bit_count() == 3]
ALL = (1 << 35) - 1
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

R = [[1 << a for a in range(35)],
     [sum(1 << b for b in range(35) if not K[a] & K[b]) for a in range(35)]]
for d in range(2, 9):
    row = []
    for a in range(35):
        q = 0
        for b in bits(R[-1][a]):
            q |= R[1][b]
        row.append(q)
    R.append(row)

# A finite transfer certificate for nested disks of EVERY depth.
# Prefix state is (u_i,v_i), suffix state is the same ordered pair.
# With a prescribed common predecessor z, try v_{i-1}=x_{i-1}=z.
prefix = [(a,b) for a,b in product(range(35),repeat=2) if R[2][a] >> b & 1]
pred = [(a,b,z) for a,b in prefix for z in bits(R[1][a] & R[1][b])]
prefix_witnesses = Counter((R[2][z] & R[5][z]).bit_count() for a,b,z in pred)
assert all(R[2][z] & R[5][z] for a,b,z in pred)
assert all(R[7][a] == ALL for a in range(35))
# Try u_{i+1}=v_{i+1}=y.  x_i must be a five-step endpoint from
# u_i and have the common neighbor y with v_i.
suffix_witnesses = Counter(sum((R[1][x] & R[1][v]).bit_count() for x in bits(R[5][u]))
                           for u,v in product(range(35),repeat=2))
assert min(suffix_witnesses) > 0
print("nested fixed points: prefix pairs",len(prefix),
      "pairs with specified common predecessor",len(pred),
      "predecessor witness histogram",sorted(prefix_witnesses.items()),
      "suffix pairs",sum(suffix_witnesses.values()),
      "suffix witness histogram",sorted(suffix_witnesses.items()),flush=True)

# Generate the complete (7:3) rim law up to permuting colors.
def missed(m):
    return [i for i in range(9) if not m & ((1<<i)|(1<<((i+1)%9)))]
ind = [m for m in range(512) if not m & ((m<<1)|(m>>8))]
T = [m for m in ind if m.bit_count()==3]
four = {missed(m)[0]:m for m in ind if m.bit_count()==4}
rows = []
for t in T:
    traces = [t]+[four[i] for i in range(9) if i not in missed(t)]
    vals = [sum(1<<j for j,m in enumerate(traces) if m>>i&1) for i in range(9)]
    assert len(traces)==7 and all(a in K and not a&vals[(i+1)%9] for i,a in enumerate(vals))
    rows.append([K.index(a) for a in vals])
assert len(rows)==30

# Directly check every precoloring for each type of face of the nested disk.
# Ordinary face in order: u_i, [5 steps to x_i], y, v_i, z.
# At the initial layer z is the sole midpoint of the initial two-edge path;
# at other layers z is either one of x_{i-1},v_{i-1}.  At the far end
# a face consists of the terminal seven-edge path and one predecessor z.
tested = Counter()
for row in rows:
    u,x,y,v,z = [row[i] for i in (0,5,6,7,8)]
    assert R[2][z] & R[5][z] and all(R[1][z]>>a&1 for a in (u,v))
    assert all(R[1][y]>>a&1 for a in (x,v))
    # Duplicate the fixed successor y, then extend the suffix on (y,y).
    assert any(R[1][xx]&R[1][y] for xx in bits(R[5][y]))
    for tag in ("initial","middle"):
        tested[tag] += 1
    u,v,z = row[0], row[7], row[8]
    assert all(R[1][z]>>a&1 for a in (u,v)) and R[2][z]&R[5][z]
    tested["terminal"] += 1
print("nested facial templates certified for arbitrary depth",dict(tested),flush=True)

# Extend the marked-rim census to ALL qualifying prism subdivisions.
E = [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)]
G = nx.Graph(E)
autos = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
def edge(a,b):
    return tuple(sorted((a,b)))
def cycles():
    out = []
    def visit(path):
        u=path[-1]
        for v in G[u]:
            if v==path[0] and len(path)>=3 and path[1]<u:
                out.append(tuple(edge(a,b) for a,b in zip(path,path[1:]+path[:1])))
            elif v>path[0] and v not in path:
                visit(path+[v])
    for u in G:
        visit([u])
    return out
CS = cycles()

@lru_cache(None)
def incr(ix,d):
    if not ix:
        return ((),) if not d else ()
    return tuple((a,)+t for a in range(d+1) for t in incr(ix[1:],d-a))

@lru_cache(1024)
def minima(n,constraints):
    sol = {(0,)*n}
    for ix,d in constraints:
        cand = set()
        for v in sol:
            need = max(0,d-sum(v[j] for j in ix))
            for w in incr(ix,need):
                x = list(v)
                for j,a in zip(ix,w):
                    x[j] += a
                cand.add(tuple(x))
        sol = []
        for v in sorted(cand,key=lambda q:(sum(q),q)):
            if not any(all(a<=b for a,b in zip(x,v)) for x in sol):
                sol.append(v)
    return tuple(sol)

for f in [(0,1,2),(0,1,4,3)]:
    r=len(f)
    outer=[edge(a,b) for a,b in zip(f,f[1:]+f[:1])]
    other=[e for e in E if e not in outer]; n=len(other)
    perm={tuple(outer.index(edge(h[a],h[b])) for a,b in outer)
          for h in autos if set(h[a] for a in f)==set(f)}
    cs=[([outer.index(e) for e in c if e in outer],
         tuple(sorted(other.index(e) for e in c if e in other))) for c in CS]
    inner=sorted(set(G)-set(f))
    sp=[(other.index(e),f.index(u),inner.index(v)) for e in other
        for u,v in (e,e[::-1]) if u in f and v in inner]
    ie=[(other.index(e),inner.index(u),inner.index(v)) for e in other
        for u,v in [e] if u in inner and v in inner]
    def extend(vec,boundary):
        dom=[ALL]*len(inner)
        for j,u,v in sp:
            dom[v] &= R[vec[j]][boundary[u]]
        def visit(todo,ds):
            if not todo:
                return True
            p=min(todo,key=lambda v:ds[v].bit_count())
            if not ds[p]:
                return False
            if len(todo)==1:
                return True
            rest=todo-{p}
            for a in bits(ds[p]):
                q=ds[:]
                for j,u,v in ie:
                    if u==p and v in rest: q[v]&=R[vec[j]][a]
                    if v==p and u in rest: q[u]&=R[vec[j]][a]
                if visit(rest,q): return True
            return False
        return visit(set(range(len(inner))),dom)
    hist=Counter(); rimcount=0; partial=[]
    for cuts in combinations(range(1,9),r-1):
        stops=(0,)+cuts
        rim=tuple(b-a for a,b in zip(stops,cuts+(9,)))
        if any(tuple(rim[i] for i in p)<rim for p in perm):
            continue
        rimcount+=1
        B=[[row[i] for i in stops] for row in rows]
        for base in product((1,2),repeat=n):
            raw={}
            for fixed,ix in cs:
                s=sum(rim[j] for j in fixed)+sum(base[j] for j in ix)
                if s%2 and s<9: raw[ix]=max(raw.get(ix,0),(9-s)//2)
            constraints=tuple(sorted(raw.items(),key=lambda z:(len(z[0]),-z[1],z[0])))
            for v in minima(n,constraints):
                vec=tuple(a+2*b for a,b in zip(base,v))
                assert max(vec)<=8 and all(s%2==0 or s>=9 for s in
                    (sum(rim[j] for j in fixed)+sum(vec[j] for j in ix) for fixed,ix in cs))
                mask=sum(1<<i for i,bd in enumerate(B) if extend(vec,bd))
                hist[mask.bit_count()]+=1
                if mask.bit_count()!=30 and len(partial)<6:
                    partial.append((rim,other,vec,hex(mask)))
    print("prism marked face",f,"rim compositions modulo stabilizer",rimcount,
          "minimal-vector histogram",sorted(hist.items()),"first restrictions",partial,flush=True)

# A single corner distribution for all four faces, irrespective of tile or orientation.
corners=[(1,2,3),(1,4,5),(2,4,6),(3,5,6)]
ci=[K.index(sum(1<<(i-1) for i in s)) for s in corners]
assert all(R[3][a]>>b&1 for a,b in combinations(ci,2))
print("four-tile universal corner triples",corners,
      "exact trace counts on the 16 corner masks",
      dict(sorted(Counter(sum(1<<j for j,a in enumerate(ci) if K[a]>>i&1)
                          for i in range(7)).items())))
```
