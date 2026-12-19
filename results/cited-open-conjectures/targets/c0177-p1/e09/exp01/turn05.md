```python
import itertools as it
import time, warnings
from collections import Counter, defaultdict
from functools import lru_cache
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

P=[(0,x,y) for x in (1,2) for y in (1,2,3)]
P += [(2,0,y) for y in (1,2,3)] + [(3,x,0) for x in (1,2)]
def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m-=t
def mins(ms):
    ans=[]
    for m in sorted(set(ms),key=lambda m:(m.bit_count(),m)):
        if not any(m&t==t for t in ans): ans.append(m)
    return ans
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

# The first 11 options supply exact clearances. The next 11 supply only
# lower bounds at the same points; no option is allowed to fake a shell hit.
# Omitting the (0,0) lower bound costs nothing for soundness or exact queries.
def options(m):
    lo=sum(1<<i for i,(_,a,b) in enumerate(P)
           if any(x>=a and y>=b for j,(_,x,y) in enumerate(P) if m>>j&1))
    return m|(lo<<11)

class Op:
    def __init__(self,B,r,ps):
        n,d,cl=B
        cl=cl.copy()
        aux=4*n
        loc=[[(4*v+1+c,d[r][v],True) for v in range(n)] for c in (2,3)]
        self.gps=[]
        for i,p in enumerate(ps):
            gp=[]
            for j,(_,x,y) in enumerate(P+P):
                aux+=1
                z=aux
                gp.append(z)
                for k,(t,h) in enumerate(((x,2),(y,3))):
                    loc[k].append((z,1+d[r][p]+t,j<11))
                    for v in range(n):
                        if 1+d[p][v]+t<=h: cl.append([-z,-4*v-3-k])
                for l,q in enumerate(ps[:i]):
                    span=2+d[p][q]
                    for w,(_,u,v) in zip(self.gps[l],P+P):
                        if x+span+u<=2 or y+span+v<=3:
                            cl.append([-z,-w])
            cl.append(gp)
            cl.extend([-z,-w] for z,w in it.combinations(gp,2))
            self.gps.append(gp)
        self.tests=[]
        for c,x,y in P:
            aa=[4*r+1+c]
            for k,(t,h) in enumerate(((x,2),(y,3))):
                aa.extend(-v for v,a,real in loc[k] if a<t)
                if t<h:
                    aux+=1
                    cl.append([-aux]+[v for v,a,real in loc[k] if a==t and real])
                    aa.append(aux)
            self.tests.append(aa)
        self.s=Minisat22(bootstrap_with=cl)
    def aa(self,ms):
        return [-v for m,gp in zip(ms,self.gps,strict=True) for i,v in enumerate(gp)
                if not(m>>i&1)]
    def exact(self,ms):
        aa=self.aa(ms)
        return sum(1<<i for i,q in enumerate(self.tests) if self.s.solve(assumptions=aa+q))
    def contains(self,ms,target):
        aa=self.aa(ms)
        return all(self.s.solve(assumptions=aa+self.tests[i]) for i in bits(target))
    def close(self):
        self.s.delete()

L={name:(g,base(g),ps,rs) for name,g,ps,rs in library()}
def ports(name,r):
    return [0,0] if name=="single" else [p for p in L[name][2] if p!=r]
def W(name,r,*cw): return name,r,cw
F=W("F{S_w",5)
J=W("F}GWW",6)
H=W("H}GWOKB",8)
K=W("single",0,F,J)
seeds=[F,W("P:0001",10),W("Ihe?iCcAO",8,H),W("single",0,F,F),
       W("single",0,K,K),W("Bw",0,F,F),K,J,W("E}GW",4,F),W("Bw",0,J,J),
       W("single",0,F,H),W("single",0,F,W("C}",2,F)),W("H}GGGcM",7),
       W("H{S_GsE",8),W("Bw",0,H,H),W("single",0,H,H),W("C}",2,F),W("C}",2,H)]
def expand(w):
    name,r,cw=w
    g=L[name][0].copy()
    for p,child in zip(ports(name,r),cw,strict=True):
        h,q=expand(child)
        off=len(g)
        g=nx.disjoint_union(g,h)
        g.add_edge(p,off+q)
    return g,r
def independently_measure(w):
    g,r=expand(w)
    n,d,cl=base(g)
    aux=4*n
    tests=[]
    for c,x,y in P:
        aa=[4*r+1+c]
        for col,t,h in ((2,x,2),(3,y,3)):
            aa.extend(-4*v-1-col for v in g if d[r][v]<t)
            if t<h:
                aux+=1
                cl.append([-aux]+[4*v+1+col for v in g if d[r][v]==t])
                aa.append(aux)
        tests.append(aa)
    with Minisat22(bootstrap_with=cl) as solver:
        return len(g),sum(1<<i for i,q in enumerate(tests) if solver.solve(assumptions=q))
wits={}
for w in seeds:
    n,m=independently_measure(w)
    wits[m]=w
assert len(wits)==18
print("independently expanded initial witnesses:",len(wits),flush=True)

for epoch in range(12):
    N=mins(wits)
    h=len(N)
    vals=[options(m) for m in N]
    full=(1<<h)-1
    @lru_cache(None)
    def allowed(domain):
        z=(1<<22)-1
        for i in bits(domain): z &= vals[i]
        return z
    stats=Counter()
    difficult=[]
    bad=None
    for name,(g,B,ps,rs) in L.items():
        for r in rs:
            pp=ports(name,r)
            ar=len(pp)
            op=Op(B,r,pp)
            targets=mins(wits)
            raw=op.exact([allowed(full)]*ar)
            stats["root operators"]+=1
            if not any(raw&t==t for t in targets):
                # Search for a tuple not covered by the current certificates.
                # A certificate box is blocked only after one minimal literal
                # signature is proved present for EVERY tuple in that box.
                sel=[[1+i*h+j for j in range(h)] for i in range(ar)]
                layout_cl=[row for row in sel]+[[-a,-b] for row in sel
                                                  for a,b in it.combinations(row,2)]
                count=0
                with Minisat22(bootstrap_with=layout_cl) as layouts:
                    while layouts.solve():
                        pos=set(layouts.get_model() or [])
                        js=[next(j for j,v in enumerate(row) if v in pos) for row in sel]
                        ds=[1<<j for j in js]
                        exact=op.exact([vals[j] for j in js])
                        target=next((t for t in targets if t&exact==t),None)
                        if target is None:
                            w=W(name,r,*(wits[N[j]] for j in js))
                            n,check=independently_measure(w)
                            assert check==exact
                            wits[exact]=w
                            targets=mins(wits)
                            target=exact
                            print("new literal minimum",epoch,name,r,hex(exact),
                                  "expanded order",n,"children",[hex(N[j]) for j in js],
                                  flush=True)
                        # Prefer leaving far sockets unrestricted.
                        for i in sorted(range(ar),key=lambda i:-B[1][r][pp[i]]):
                            old=ds[i]
                            ds[i]=full
                            if op.contains([allowed(q) for q in ds],target):
                                continue
                            ds[i]=old
                            for j in bits(full^old):
                                old=ds[i]
                                ds[i]|=1<<j
                                if not op.contains([allowed(q) for q in ds],target):
                                    ds[i]=old
                        layouts.add_clause([v for dom,row in zip(ds,sel)
                                            for j,v in enumerate(row) if not(dom>>j&1)])
                        count+=1
                        if count==500 or time.monotonic()-start>265:
                            print("budget diagnostic",epoch,name,r,ar,"boxes",count,
                                  "stats",dict(stats),"minima",list(map(hex,mins(wits))),
                                  flush=True)
                            if time.monotonic()-start>265: raise SystemExit
                difficult.append((count,name,r))
                stats["generalized boxes"]+=count
            else:
                stats["uniformly covered"]+=1
            stats["ordered layouts"]+=h**ar
            op.close()
    print("epoch",epoch,"inputs",h,"stats",dict(stats),
          "hardest covers",sorted(difficult,reverse=True)[:8],
          "seconds",round(time.monotonic()-start,1),flush=True)
    if mins(wits)==N:
        pair_counts=[]
        for a,b in it.combinations_with_replacement(N,2):
            s=sum((c==0 or c!=e) and x+u>=2 and y+v>=3
                  for i,(c,x,y) in enumerate(P) if a>>i&1
                  for j,(e,u,v) in enumerate(P) if b>>j&1)
            pair_counts.append(s)
            if not s: bad=(a,b)
        print("literal fixed point",list(map(hex,N)),"unordered pairs",len(pair_counts),
              "compatible-pair-count histogram",sorted(Counter(pair_counts).items()),
              "incompatible example",bad,flush=True)
        for t in N:
            print("minimum",hex(t),"witness",wits[t])
        if bad:
            a,b=bad
            g,r=expand(wits[a])
            f,q=expand(wits[b])
            n=len(g)
            g=nx.disjoint_union(g,f)
            g.add_edge(r,n+q)
            _,_,cl=base(g)
            with Minisat22(bootstrap_with=cl) as solver: assert not solver.solve()
            print("full-distance UNSAT",len(g),sorted(g.edges()))
        break
```
