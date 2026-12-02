```python
import ctypes as ct
import itertools as it
import math, shutil, subprocess, tempfile, time
from collections import defaultdict, Counter
from pathlib import Path
import networkx as nx
from pysat.solvers import Glucose3

start=time.monotonic()
S=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
def accept(ps):
    return {q for q in P if any(all(x+1+y>s for x,y,s in zip(p,q,S)) for p in ps)}
def cert(ps):
    return (any(p[0]==0 and p[3]>=3 for p in ps)
            or any(p[0]==0 and p[2]>=2 and p[3]>=2 for p in ps)
            or (any(p[0]==0 and p[2]>=2 for p in ps)
                and any(p[2]==0 and p[3]>=3 for p in ps)))
fronts=[{P[i] for i in ii} for ii in ((4,10),(2,8),(3,9,14))]
allows=[accept(f) for f in fronts]
assert all(all(p[3]>0 for p in f) for f in fronts)
assert all(accept(f)&g for f,g in it.combinations_with_replacement(fronts,2))
assert allows==[{p for p in P if p[3]!=0},{p for p in P if p[2]!=0},
                {p for p in P if not(p[3]<=1 and p[2]<=1)}]
print("Three sufficient boundaries, with no D-root child needed:",fronts,flush=True)

# For arbitrary positive-length paths replacing edges, two adjacent non-output
# subdivision sites on a path can be suppressed together. In the reverse
# direction insert opposite low colours, respecting the original adjacent
# endpoint colours. Each inserted site's closed neighbourhood then contains
# at most one high-colour vertex. At old sites high clearances only increase.
# Thus only the parities of site counts matter, independently on each side
# of the output. When sites are adjacent choose every child root non-D:
# distinct child roots are at distance >=3, and a child contributes no
# uncapped high-colour distance to the output (C >=2, D >=3).
src=r'''
#include <cstdint>
#include <cstring>
using U=uint64_t;
struct E{
 int n,m,N,uv[32][2],kind[32],site[32],ns,choice[32],root,failed=-1;
 U base[64]{},a[64],r2[64],r3[64],cross[64],all,bc,bd;
 long long count[7]{};
 static int ix(U x){return __builtin_ctzll(x);}
 bool sat(U u,U A,U B,U C,U D){
   if(!u)return true;
   if(u&~(A|B|C|D))return false;
   U l=A|B,h=C|D,ab=A&B,cd=C&D;
   U z=u&~(ab|cd|(l&h));
   if(!z)z=u&~((ab&h)|(cd&l));
   if(!z)z=u&~(ab&cd);
   if(!z)z=u;
   U b=z&-z,w=u^b;int v=ix(b);
   return ((b&A)&&sat(w,A&~a[v],B,C,D)) ||
          ((b&B)&&sat(w,A,B&~a[v],C,D)) ||
          ((b&C)&&sat(w,A,B,C&~r2[v],D&~cross[v])) ||
          ((b&D)&&sat(w,A,B,C&~cross[v],D&~r3[v]));
 }
 bool pin(int c,int mc,int md){
   U b=1ull<<root,A=all,B=all,C=all&~bc,D=all&~bd;
   U box[]={0,b,b|a[root],b|r2[root]};
   C&=~box[mc];D&=~box[md];
   if(c==0)A&=~a[root];
   else{if(!(b&C))return false;C&=~r2[root];D&=~cross[root];}
   return sat(all^b,A,B,C,D);
 }
 bool certify(int depth){
   count[1]++;bc=bd=0;std::memset(cross,0,N*sizeof(U));
   for(int i=0;i<ns;i++){
     int v=site[i],k=kind[i];U b=1ull<<v;
     if(!k||k==1)bd|=b;
     if(!k||k==2)bc|=b;
     if(!k||k==3){
       U cell=a[v]|b;
       for(U t=cell;t;t&=t-1)cross[ix(t)]|=cell;
     }
   }
   if(pin(0,1,3)){count[3]++;return true;}
   if(pin(0,2,2)){count[4]++;return true;}
   if(pin(0,2,1)&&pin(2,0,3)){count[5]++;return true;}
   if(!depth)count[2]++;
   if(depth==ns)return false;
   for(int k=1;k<=3;k++){
     kind[depth]=k;if(!certify(depth+1))return false;
   }
   kind[depth]=0;return true;
 }
 void link(int u,int v){a[u]^=1ull<<v;a[v]^=1ull<<u;}
 bool check(int e,int nearU,int nearV,int mask){
   N=n;ns=0;root=N++;std::memcpy(a,base,n*sizeof(U));a[root]=0;
   int u=uv[e][0],v=uv[e][1];link(u,v);
   if(nearU){int p=N++;a[p]=0;link(u,p);u=p;site[ns++]=p;}
   if(nearV){int p=N++;a[p]=0;link(v,p);v=p;site[ns++]=p;}
   link(u,root);link(root,v);
   for(U q=mask;q;q&=q-1){
     int i=ix(q);int j=i+(i>=e);u=uv[j][0];v=uv[j][1];int p=N++;
     a[p]=0;link(u,v);link(u,p);link(p,v);site[ns++]=p;
   }
   all=(1ull<<N)-1;
   for(int v=0;v<N;v++){
     U s=a[v];for(U t=a[v];t;t&=t-1)s|=a[ix(t)];r2[v]=s;
   }
   for(int v=0;v<N;v++){
     U s=r2[v];for(U t=a[v];t;t&=t-1)s|=r2[ix(t)];r3[v]=s;
   }
   count[0]++;std::memset(kind,0,ns*sizeof(int));return certify(0);
 }
};
extern "C" int run(int n,int m,int *edges,int e,int left,int right,int *masks,int len,
                   long long *stats,int *bad){
 E g{};g.n=n;g.m=m;
 for(int i=0;i<m;i++){
   int u=edges[2*i],v=edges[2*i+1];g.uv[i][0]=u;g.uv[i][1]=v;
   g.base[u]|=1ull<<v;g.base[v]|=1ull<<u;
 }
 int hit=0;
 for(int i=0;i<len;i++)if(!g.check(e,left,right,masks?masks[i]:i)){
   bad[0]=masks?masks[i]:i;bad[1]=g.ns;
   for(int j=0;j<g.ns;j++)bad[2+j]=g.kind[j];
   hit=1;break;
 }
 for(int i=0;i<7;i++)stats[i]=g.count[i];return hit;
}
'''
def edges(g):return sorted(tuple(sorted(e)) for e in g.edges())
def sub(g,es):
    h=g.copy()
    for r,(u,v) in enumerate(es,len(g)):
        h.remove_edge(u,v);h.add_edges_from(((u,r),(v,r)))
    return h
def key(g):
    rows=[]
    for _,ds in nx.all_pairs_shortest_path_length(g):
        row=[[0,0] for _ in range(max(ds.values())+1)]
        for v,i in ds.items():
            row[i][0]+=1;row[i][1]+=sum(ds[w]==i for w in g[v])
        rows.append(tuple(map(tuple,row)))
    return tuple(sorted(rows))
def small():
    by={4:[nx.complete_graph(4)]}
    for n in (6,8,10,12):
        bins=defaultdict(list)
        def add(h):
            b=bins[key(h)]
            if not any(nx.is_isomorphic(h,q) for q in b):b.append(h)
        for g in by[n-2]:
            for es in it.combinations(edges(g),2):
                h=sub(g,es);h.add_edge(n-2,n-1);add(h)
            for v in g:
                a,b,c=sorted(g[v]);x,y=n-2,n-1;h=g.copy()
                h.remove_edges_from([(v,b),(v,c)])
                h.add_edges_from([(v,x),(x,y),(y,v),(x,b),(y,c)]);add(h)
        for g in by.get(n-4,[]):
            for a,b in edges(g):
                w,x,y,z=range(n-4,n);h=g.copy();h.remove_edge(a,b)
                h.add_edges_from([(a,w),(w,x),(w,y),(x,y),(x,z),(y,z),(z,b)]);add(h)
        for i in range(4,(n-2)//2+1,2):
            for g in by[i]:
                for f in by[n-2-i]:
                    for e in edges(g):
                        for t in edges(f):
                            h=nx.disjoint_union(sub(g,[e]),sub(f,[t]))
                            h.add_edge(i,n-1);add(h)
        by[n]=[g for b in bins.values() for g in b]
    assert list(map(len,by.values()))==[1,2,5,19,85]
    return by

def placements(g):
    es=edges(g);ix={e:i for i,e in enumerate(es)}
    aut=list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    seen=set()
    for j,(u,v) in enumerate(es):
        for a,b in it.product(range(2),repeat=2):
            if (j,a,b) in seen:continue
            orb=set()
            for f in aut:
                p,q=f[u],f[v]
                if p<q:orb.add((ix[p,q],a,b))
                else:orb.add((ix[q,p],b,a))
            seen.update(orb);yield j,a,b,len(orb)
    assert len(seen)==4*len(es)

def form(g):
    ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3));cs=[]
    for u,row in ds.items():
        vs=[4*u+i+1 for i in range(4)]
        cs.append(vs);cs.extend([-a,-b] for a,b in it.combinations(vs,2))
        for v,d in row.items():
            if v>u:cs.extend([-vs[i],-(4*v+i+1)] for i,s in enumerate(S) if d<=s)
    return cs,ds
def direct(g,r):
    cs,ds=form(g);out=set()
    for p in P:
        ext=[]
        for i,(v,s) in enumerate(zip(p,S)):
            ext.extend([-(4*w+i+1)] for w,d in ds[r].items() if d<v)
            if v<s:ext.append([4*w+i+1 for w,d in ds[r].items() if d==v])
        with Glucose3(bootstrap_with=cs+ext) as q:
            if q.solve():out.add(p)
    return out
def leaf(s,e):
    g=nx.from_graph6_bytes(s.encode());return sub(g,(e,)),len(g)
L=leaf('KJ?kcS?QK@?d',(4,7));B=nx.from_graph6_bytes(b'KIOgcUC_`_?F')
h=sub(B,[(0,9),(1,2)]);l=len(h);h=nx.disjoint_union(h,L[0]);h.add_edge(13,l+L[1])
kids=[leaf('ENqg',(0,3)),L,(h,12)]
for (g,r),a in zip(kids,allows):
    pp=direct(g,r);assert accept(pp)==accept({p for p in pp if p[3]!=0})==a
def assemble(g,e,a,b,mark,types):
    es=edges(g);u,v=es.pop(e);h=g.copy();h.remove_edge(u,v);r=len(h);h.add_node(r);sites=[]
    if a:
        p=len(h);h.add_edge(u,p);u=p;sites.append(p)
    if b:
        p=len(h);h.add_edge(v,p);v=p;sites.append(p)
    h.add_edges_from(((u,r),(r,v)))
    for i,(u,v) in enumerate(es):
        if mark>>i&1:
            p=len(h);h.remove_edge(u,v);h.add_edges_from(((u,p),(p,v)));sites.append(p)
    assert len(types)==len(sites)
    for p,j in zip(sites,types):
        k,z=kids[j-1];off=len(h);h=nx.disjoint_union(h,k);h.add_edge(p,off+z)
    return h,r

by=small();failed=None;total=Counter()
with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/'t.cpp').write_text(src)
    subprocess.run([shutil.which("c++"),"-std=c++11","-O3","-shared","-fPIC",str(path/'t.cpp'),"-o",str(path/'t.so')],check=True)
    lib=ct.CDLL(str(path/'t.so'));I=ct.c_int;L64=ct.c_longlong;IP=ct.POINTER(I)
    lib.run.argtypes=[I,I,IP,I,I,I,IP,I,ct.POINTER(L64),IP];lib.run.restype=I
    for n,graphs in by.items():
        m=3*n//2;stats=Counter();done=0
        for g in graphs:
            es=edges(g);flat=(I*(2*m))(*(x for e in es for x in e));bad=(I*40)()
            for j,a,b,wt in placements(g):
                c=(L64*7)()
                hit=lib.run(n,m,flat,j,a,b,None,1<<(m-1),c,bad)
                stats["placements"]+=wt*c[0];stats["directly scanned"]+=c[0]
                stats["branched placements"]+=wt*c[2]
                if hit:
                    ts=list(bad[2:2+bad[1]]);H,r=assemble(g,j,a,b,bad[0],ts);ps=direct(H,r)
                    assert not cert(ps)
                    failed=(H,r,ps)
                    print("Outside invariant: graph6/root",nx.to_graph6_bytes(H,header=False).strip().decode(),r,
                          "order",len(H),"profiles",sorted(ps),flush=True)
                    break
            if failed:break
            done+=1
            if time.monotonic()-start>258:break
        print("Order",n,"complete cores",done,"counters",dict(stats),"elapsed",round(time.monotonic()-start,1),flush=True)
        if done!=len(graphs):break
        assert stats["placements"]==len(graphs)*4*m*(1<<(m-1))
        total.update(stats)
print("Totals for completed orders:",dict(total),flush=True)
if failed:
    H,r,ps=failed
    for f,t in kids+[(H,r)]:
        if accept(ps)&direct(f,t):continue
        G=nx.disjoint_union(H,f);G.add_edge(r,len(H)+t);cs,_=form(G)
        with Glucose3(bootstrap_with=cs,with_proof=True) as q:
            assert not q.solve()
            print("Joined UNSAT: graph6",nx.to_graph6_bytes(G,header=False).strip().decode(),
                  "clauses",len(cs),"proof additions/deletions",len(q.get_proof()),flush=True)
        break
else:
    print("Every tested normalized placement preserved the D-free boundary invariant.",flush=True)
```
