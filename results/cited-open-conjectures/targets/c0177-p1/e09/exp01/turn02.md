```python
from pathlib import Path
import pickle
from collections import Counter
import itertools as it
import networkx as nx

W = Path("bridge_profiles_hsnh787a")
exec((W/"bridge.py").read_text())
with (W/"base.pkl").open("rb") as f:
    lib, rows = pickle.load(f)

src = r'''
class Parent:
    def __init__(self,g,r,ports):
        self.g,self.r,self.ports=g,r,tuple(ports)
        cl,d=base_cnf(g)
        self.d=d
        n=len(g)
        V=lambda v,c: 1+4*v+c
        self.z=[[4*n+1+i*len(P)+j for j in range(len(P))]
                for i in range(len(ports))]
        aux=4*n+len(ports)*len(P)
        # Each A profile represents both low root colours. The only possible
        # low conflict outside that child is with its incident block vertex.
        for i,p in enumerate(ports):
            zs=self.z[i]
            cl.append(zs)
            cl.extend([-a,-b] for a,b in it.combinations(zs,2))
            for z,(_,x,y) in zip(zs,P):
                for v in g:
                    for c,h,t in ((2,2,x),(3,3,y)):
                        if t+1+d[p][v]<=h:
                            cl.append([-z,-V(v,c)])
                for j,q in enumerate(ports[:i]):
                    span=2+d[p][q]
                    for w,(_,xx,yy) in zip(self.z[j],P):
                        if x+span+xx<=2 or y+span+yy<=3:
                            cl.append([-z,-w])
        exact={}
        for c,h in ((2,2),(3,3)):
            loc=[(V(v,c),d[r][v]) for v in g]
            loc += [(z,d[r][p]+1+t[c-1]) for p,zs in zip(ports,self.z)
                    for z,t in zip(zs,P)]
            for k in range(h+1):
                req=[-v for v,a in loc if a<k]
                if k<h:
                    aux+=1
                    cl.append([-aux]+[v for v,a in loc if a==k])
                    req.append(aux)
                exact[c,k]=req
        self.tests=[[V(r,c)]+exact[2,x]+exact[3,y] for c,x,y in P]
        self.sol=Minisat22(bootstrap_with=cl)

    def inputs(self,ms):
        return [-v for m,zs in zip(ms,self.z,strict=True) for j,v in enumerate(zs)
                if not(m>>j&1)]
    def query(self,ms):
        aa=self.inputs(ms)
        return sum(1<<j for j,t in enumerate(self.tests)
                   if self.sol.solve(assumptions=aa+t))
    def close(self):
        self.sol.delete()

def joinok(m,n):
    for i,(c,x,y) in enumerate(P):
        for j,(b,u,v) in enumerate(P):
            if m>>i&n>>j&1 and (c==0 or c!=b) and x+u>=2 and y+v>=3:
                return True
    return False

def expand(w,lib):
    # Witness: ("base", j, r) or ("join", j, r, child witnesses).
    # j=-1 is the one-vertex block with two coincident child sockets.
    tag,j,r,*rest=w
    g=nx.empty_graph(1) if j==-1 else lib[j][1].copy()
    if tag=="join":
        ps=[0,0] if j==-1 else [p for p in lib[j][2] if p!=r]
        for p,cw in zip(ps,rest[0],strict=True):
            h,q=expand(cw,lib)
            off=len(g)
            g=nx.disjoint_union(g,h)
            g.add_edge(p,off+q)
    return g,r
'''
(W/"parent.py").write_text(src)
exec(src)

wits={}
for j,r,m in rows:
    w=("base",j,r)
    if m not in wits or len(lib[j][1])<len(lib[wits[m][1]][1]):
        wits[m]=w
junc=nx.empty_graph(1)
vm=next(iter(bare(junc,[0]).values()))
wits[vm]=("base",-1,0)

# First close the unary operators and the two-child singleton exactly.
ops=[]
for j,(name,g,ps,rs) in enumerate(lib):
    if len(ps)==2:
        for r in rs:
            ops.append((j,r,Parent(g,r,[p for p in ps if p!=r])))
ops.append((-1,0,Parent(junc,0,[0,0])))
print("unary block/root operators",len(ops)-1,flush=True)
touched=set()
for k in range(20):
    M=mins(wits)
    bad=[(a,b) for a,b in it.combinations_with_replacement(M,2) if not joinok(a,b)]
    print("round",k,"types known",len(wits),"minima",list(map(hex,M)),
          "incompatible",bad,flush=True)
    if bad: break
    for j,r,op in ops:
        for ms in (it.product(M,repeat=1) if j!=-1 else it.combinations_with_replacement(M,2)):
            key=j,r,ms
            if key in touched: continue
            touched.add(key)
            m=op.query(ms)
            if m not in wits:
                wits[m]=("join",j,r,tuple(wits[t] for t in ms))
    if mins(wits)==M: break
for _,_,op in ops: op.close()
M=mins(wits)
for m in M:
    h,r=expand(wits[m],lib)
    direct=bare(h,[r])[r]
    assert direct==m,(hex(m),hex(direct))
    print("verified minimum",hex(m),signature_names(m),"order",len(h),
          "top",wits[m][:3])
with (W/"unary.pkl").open("wb") as f: pickle.dump(wits,f)
print("exact layouts evaluated",len(touched),flush=True)
```
