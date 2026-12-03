```python
import itertools as it
import time, warnings
from collections import Counter, defaultdict
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Minisat22
warnings.filterwarnings("ignore", category=UserWarning, module="networkx")
start = time.monotonic()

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
def library():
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
    yield "single",nx.empty_graph(1),[0,0,0],[0]

def base(g):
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

P=[(0,x,y) for x in (1,2) for y in (1,2,3)]
P += [(2,0,y) for y in (1,2,3)] + [(3,x,0) for x in (1,2)]
cells=list(it.product(range(3),range(4)))
def down(points):
    return sum(1<<i for i,(x,y) in enumerate(cells)
               if any(a>=x and b>=y for a,b in points))
def front(m):
    return [(x,y) for i,(x,y) in enumerate(cells) if m>>i&1
            and not any(m>>j&1 and a>=x and b>=y and i!=j
                        for j,(a,b) in enumerate(cells))]
def project(m):
    return down([(x,y) for i,(_,x,y) in enumerate(P) if m>>i&1])
def mins(ms):
    ans=[]
    for m in sorted(set(ms),key=lambda m:(m.bit_count(),m)):
        if not any(m&t==t for t in ans): ans.append(m)
    return ans

class Op:
    # Each option (x,y,real) provides simultaneous lower bounds.
    # Only a real option can affirm equality on a nonsaturated shell.
    def __init__(self,B,r,ps,options):
        n,d,cl=B
        cl=cl.copy()
        aux=4*n
        loc=[[(4*v+1+c,d[r][v],True) for v in range(n)] for c in (2,3)]
        self.groups=[]
        for i,p in enumerate(ps):
            gp=[]
            for x,y,real in options:
                aux+=1
                z=aux
                gp.append((z,x,y,real))
                for k,(t,h) in enumerate(((x,2),(y,3))):
                    loc[k].append((z,1+d[r][p]+t,real))
                    for v in range(n):
                        if 1+d[p][v]+t<=h: cl.append([-z,-4*v-3-k])
                for j,q in enumerate(ps[:i]):
                    span=2+d[p][q]
                    for w,u,v,_ in self.groups[j]:
                        if x+span+u<=2 or y+span+v<=3:
                            cl.append([-z,-w])
            cl.append([z for z,x,y,real in gp])
            cl.extend([-z,-w] for (z,*_),(w,*_) in it.combinations(gp,2))
            self.groups.append(gp)
        self.lower=[[-z for k,b in enumerate(cell) for z,t,_ in loc[k] if t<b]
                    for cell in cells]
        self.tests=[]
        for c,x,y in P:
            aa=[4*r+1+c]+self.lower[4*x+y]
            for k,(t,h) in enumerate(((x,2),(y,3))):
                if t<h:
                    aux+=1
                    cl.append([-aux]+[v for v,a,real in loc[k] if a==t and real])
                    aa.append(aux)
            self.tests.append(aa)
        self.s=Minisat22(bootstrap_with=cl)
    def aa(self,ms):
        return [-z for m,gp in zip(ms,self.groups,strict=True)
                for i,(z,*_) in enumerate(gp) if not(m>>i&1)]
    def exact(self,ms):
        aa=self.aa(ms)
        return sum(1<<i for i,q in enumerate(self.tests) if self.s.solve(assumptions=aa+q))
    def close(self):
        self.s.delete()

lib=list(library())
entries=[(name,base(g),ps,rs) for name,g,ps,rs in lib]
def ports(name,ps,r):
    return [0,0] if name=="single" else [p for p in ps if p!=r]

# Certify the full antichain for the bridge-relevant order, not merely
# self-reproduction of its intersection. Split tuples only if necessary.
M=[0x1ff,0x37f,0x777]
common=M[0]&M[1]&M[2]
assert front(common)==[(1,2),(2,0)]
points=sorted({p for m in [common]+M for p in front(m)})
opt=[(a,b,False) for a,b in points]
def allow(m):
    return sum(1<<i for i,(a,b) in enumerate(points) if m>>(4*a+b)&1)
dom={m:allow(m) for m in [common]+M}
stats=Counter()
covers=Counter()
uncovered=[]
for name,B,ps,rs in entries:
    for r in rs:
        pp=ports(name,ps,r)
        op=Op(B,r,pp,opt)
        ar=len(pp)
        def visit(ms):
            stats["partial nodes"]+=1
            aa=op.aa([dom[m] for m in ms]+[dom[common]]*(ar-len(ms)))
            sat={}
            for m in M:
                for a,b in front(m):
                    if (a,b) not in sat:
                        sat[a,b]=op.s.solve(assumptions=aa+op.lower[4*a+b])
                    if not sat[a,b]: break
                else:
                    covers[len(ms)]+=1
                    stats["certified ordered tuples"]+=len(M)**(ar-len(ms))
                    return
            if len(ms)==ar:
                uncovered.append((name,r,ms))
                return
            for m in M: visit(ms+(m,))
        visit(())
        op.close()
print("full projected antichain closure",dict(stats),"certificate nodes by split depth",
      sorted(covers.items()),"uncovered",len(uncovered),uncovered[:2],flush=True)

# Independently verify the three signatures used as minimal witnesses on their
# expanded graphs, and print explicit full-distance colourings for each frontier.
def g6(s): return nx.from_graph6_bytes(s.encode())
H=g6("H}GWOKB")
F=g6("F{S_w")
T=nx.cycle_graph(3)
for p in (1,2):
    off=len(T)
    T=nx.disjoint_union(T,H)
    T.add_edge(p,off+8)
for g,r,m in [(H,8,M[0]),(T,0,M[1]),(F,5,M[2])]:
    op=Op(base(g),r,[],[])
    raw=op.exact(())
    assert project(raw)==m
    d=nx.single_source_shortest_path_length(g,r)
    D=dict(nx.all_pairs_shortest_path_length(g))
    words=[]
    for x,y in front(m):
        assert op.s.solve(assumptions=op.lower[4*x+y])
        pos=set(op.s.get_model())
        word=[next(c for c in range(4) if 4*v+1+c in pos) for v in range(len(g))]
        assert all(D[a][b]>(1,1,2,3)[word[a]] for a,b in it.combinations(g,2)
                   if word[a]==word[b])
        actual=tuple(min([h]+[d[v] for v in g if word[v]==c]) for c,h in ((2,2),(3,3)))
        assert actual==(x,y)
        words.append(((x,y),"".join("ABCD"[c] for c in word)))
    print("full graph witness",len(g),r,"raw",hex(raw),"frontier and words",words,flush=True)
    op.close()

# Investigate the literal, non-downward-closed signature antichain.
real=[(x,y,True) for _,x,y in P]
wits={}
for j,(name,B,ps,rs) in enumerate(entries):
    if len(ps)==1:
        r=rs[0]
        op=Op(B,r,[],[])
        wits.setdefault(op.exact(()),(j,r,()))
        op.close()
seen=set()
for k in range(20):
    N=mins(wits)
    for j,(name,B,ps,rs) in enumerate(entries):
        if not 2<=len(ps)<=3: continue
        for r in rs:
            pp=ports(name,ps,r)
            new=[ms for ms in it.product(N,repeat=len(pp)) if (j,r,ms) not in seen]
            if not new: continue
            op=Op(B,r,pp,real)
            for ms in new:
                seen.add((j,r,ms))
                m=op.exact(ms)
                wits.setdefault(m,(j,r,tuple(wits[t] for t in ms)))
            op.close()
    print("literal round",k,"known",len(wits),"minima",list(map(hex,mins(wits))),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if mins(wits)==N: break
N=mins(wits)
def witness(w):
    j,r,cs=w
    return (entries[j][0],r,tuple(map(witness,cs)))
print("literal low-arity witnesses",[(hex(m),witness(wits[m])) for m in N],flush=True)

# How much of the remaining literal search can one certify at the root of
# the child-assignment tree, using only the two universal clearance guarantees?
unresolved=Counter()
examples=[]
for name,B,ps,rs in entries:
    if len(ps)<4: continue
    for r in rs:
        pp=ports(name,ps,r)
        op=Op(B,r,pp,[(x,y,False) for x,y in front(common)])
        raw=op.exact([3]*len(pp))
        if not any(raw&t==t for t in N):
            unresolved[len(pp)]+=1
            if len(examples)<8: examples.append((name,r,hex(raw)))
        op.close()
print("literal higher-arity unresolved using only common child data",
      sorted(unresolved.items()),examples,"seconds",round(time.monotonic()-start,1),flush=True)
```
