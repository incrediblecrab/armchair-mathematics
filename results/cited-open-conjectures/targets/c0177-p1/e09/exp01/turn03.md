```python
import itertools as it
import time, warnings
from collections import Counter, defaultdict
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Minisat22
warnings.filterwarnings("ignore", category=UserWarning, module="networkx")
start = time.monotonic()

# For bridge compatibility the two low names can always be interchanged in
# a whole child. Thus it suffices to retain the downward closure of the
# simultaneous (C,D) clearance pairs; no componentwise maxima are combined.
cells = list(it.product(range(3), range(4)))
def down(points):
    return sum(1 << i for i,(a,b) in enumerate(cells)
               if any(a <= x and b <= y for x,y in points))
def front(m):
    return tuple((a,b) for i,(a,b) in enumerate(cells) if m >> i & 1
                 and not any(m >> j & 1 and x >= a and y >= b and j != i
                             for j,(x,y) in enumerate(cells)))
def minimal(ms):
    ans = []
    for m in sorted(set(ms), key=lambda x:(x.bit_count(),x)):
        if not any(t & m == t for t in ans):
            ans.append(m)
    return ans
def compatible(a,b):
    return any(x+u >= 2 and y+v >= 3 for x,y in front(a) for u,v in front(b))

def small():
    layers = [defaultdict(list) for _ in range(6)]
    def add(g):
        bucket = layers[g.number_of_edges()-len(g)][
            (len(g),nx.weisfeiler_lehman_graph_hash(g,iterations=4))]
        if not any(nx.is_isomorphic(g,h) for h in bucket):
            bucket.append(g)
    for n in range(3,11):
        add(nx.cycle_graph(n))
    for layer in layers:
        for bucket in layer.values():
            for g in bucket:
                ps = [v for v in g if g.degree(v)==2]
                if ps:
                    yield g,ps
                for a,b in it.combinations(ps,2):
                    for k in range(int(g.has_edge(a,b)),11-len(g)):
                        h=g.copy()
                        nx.add_path(h,[a,*range(len(g),len(g)+k),b])
                        add(h)
def reps(ps,perms):
    todo=set(ps)
    rs=[]
    while todo:
        r=min(todo)
        rs.append(r)
        todo.difference_update(p[r] for p in perms)
    return rs
def libgen():
    for g,ps in small():
        yield nx.to_graph6_bytes(g,header=False).strip().decode(),g,ps,reps(
            ps,list(GraphMatcher(g,g).isomorphisms_iter()))
    pairs=list(it.combinations(range(5),2))
    E=[(i,j) for i,j in it.combinations(range(10),2)
       if set(pairs[i]).isdisjoint(pairs[j])]
    group=[]
    for p in it.permutations(range(5)):
        v=[pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
        group.append([E.index(tuple(sorted((v[a],v[b])))) for a,b in E])
    todo=set(range(1,1<<15))
    while todo:
        m=min(todo)
        I=[i for i in range(15) if m>>i&1]
        images=[sum(1<<p[i] for i in I) for p in group]
        todo.difference_update(images)
        stab=[p for p,t in zip(group,images) if t==m]
        g=nx.Graph()
        g.add_nodes_from(range(10+len(I)))
        for i,(a,b) in enumerate(E):
            if i in I: nx.add_path(g,[a,10+I.index(i),b])
            else: g.add_edge(a,b)
        yield "P:%04x"%m,g,list(range(10,len(g))),[10+I.index(i) for i in reps(I,stab)]

def cnf(g):
    n=len(g)
    d=dict(nx.all_pairs_shortest_path_length(g))
    cl=[]
    for v in range(n):
        row=list(range(4*v+1,4*v+5))
        cl.append(row)
        cl.extend([-a,-b] for a,b in it.combinations(row,2))
    for a,b in it.combinations(range(n),2):
        for c,h in enumerate((1,1,2,3)):
            if d[a][b]<=h: cl.append([-4*a-1-c,-4*b-1-c])
    return n,d,cl

class Op:
    def __init__(self,base,r,ps,options):
        n,d,cl0=base
        cl=cl0.copy()
        aux=4*n
        loc=[[(4*v+1+c,d[r][v]) for v in range(n)] for c in (2,3)]
        self.groups=[]
        for i,p in enumerate(ps):
            gp=[]
            for x,y in options:
                aux+=1
                z=aux
                gp.append((z,x,y))
                for k,(t,h) in enumerate(((x,2),(y,3))):
                    loc[k].append((z,1+d[r][p]+t))
                    for v in range(n):
                        if 1+d[p][v]+t<=h: cl.append([-z,-4*v-3-k])
                for j,q in enumerate(ps[:i]):
                    span=2+d[p][q]
                    for w,u,v in self.groups[j]:
                        if x+span+u<=2 or y+span+v<=3:
                            cl.append([-z,-w])
            cl.append([z for z,x,y in gp])
            self.groups.append(gp)
        self.req=[[-z for k,bound in enumerate(cell) for z,dist in loc[k] if dist<bound]
                  for cell in cells]
        self.s=Minisat22(bootstrap_with=cl)
    def assumptions(self,inputs):
        return [-z for m,gp in zip(inputs,self.groups,strict=True) for z,x,y in gp
                if not(m>>(4*x+y)&1)]
    def exact(self,inputs):
        aa=self.assumptions(inputs)
        return sum(1<<i for i,q in enumerate(self.req) if self.s.solve(assumptions=aa+q))
    def contains(self,inputs,target):
        aa=self.assumptions(inputs)
        return all(self.s.solve(assumptions=aa+self.req[4*x+y]) for x,y in front(target))
    def close(self):
        self.s.delete()

lib=list(libgen())
entries=[(name,cnf(g),ps,rs) for name,g,ps,rs in lib]
entries.append(("single",cnf(nx.empty_graph(1)),[0,0,0],[0]))
def children(name,ps,r):
    return [0,0] if name=="single" else [p for p in ps if p!=r]

wits={}
for name,base,ps,rs in entries:
    if len(ps)==1:
        r=rs[0]
        op=Op(base,r,[],[])
        m=op.exact(())
        op.close()
        wits.setdefault(m,(name,r,()))
print("saturated one-port minima",[(front(m),wits[m]) for m in minimal(wits)],flush=True)

# Search for actual hardest pieces using small-arity operators.
seen=set()
for k in range(15):
    M=minimal(wits)
    bad=[(a,b) for a,b in it.combinations_with_replacement(M,2) if not compatible(a,b)]
    print("round",k,"minima",[(hex(m),front(m)) for m in M],"bad",bad,flush=True)
    if bad: break
    opt=sorted({p for m in M for p in front(m)})
    for name,base,ps,rs in entries:
        if not 2<=len(ps)<=3: continue
        for r in rs:
            pp=children(name,ps,r)
            new=[ms for ms in it.product(M,repeat=len(pp)) if (name,r,ms) not in seen]
            if not new: continue
            op=Op(base,r,pp,opt)
            for ms in new:
                seen.add((name,r,ms))
                m=op.exact(ms)
                wits.setdefault(m,(name,r,tuple(wits[t] for t in ms)))
            op.close()
    if minimal(wits)==M: break

M=minimal(wits)
print("low-arity closure",len(seen),"layouts",[(front(m),wits[m]) for m in M],flush=True)

# A uniform hypothetical child realising only the common lower guarantees is
# harder than ANY of the current minima. Test whether that guarantee reproduces
# itself at every possible parent, independent of depth, arity, and child mix.
common=4095
for m in M: common &= m
candidates=list(dict.fromkeys([common,down([(1,2),(2,0)]),down([(1,2)])]))
for target in candidates:
    fails=Counter()
    examples=[]
    total=0
    for name,base,ps,rs in entries:
        for r in rs:
            pp=children(name,ps,r)
            op=Op(base,r,pp,front(target))
            ok=op.contains([target]*len(pp),target)
            if not ok:
                fails["P" if name.startswith("P:") else "small/single"]+=1
                if len(examples)<8: examples.append((name,r,front(op.exact([target]*len(pp)))))
            op.close()
            total+=1
    print("common contract",front(target),"root operators",total,"failures",dict(fails),
          "examples",examples,"seconds",round(time.monotonic()-start,1),flush=True)
    if not fails: break
```
