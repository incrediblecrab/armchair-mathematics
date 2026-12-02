```python
import ctypes as ct
import itertools as it
import math, shutil, subprocess, tempfile, time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
from pysat.solvers import Glucose3

# Complete the bridge-block search for small kernels. Deleting all bridges
# of a cubic graph leaves single vertices, cycles, or subdivisions of
# bridgeless cubic MULTIGRAPHS. Distinct parallel edges can represent distinct
# paths in the original simple graph. Never toggle off an unaffected copy.
start=time.monotonic()
S=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
def accept(ps):
    return {q for q in P if any(all(a+1+b>s for a,b,s in zip(p,q,S)) for p in ps)}
fronts=[{P[i] for i in ii} for ii in ((4,10),(2,8),(3,9,14))]
allows=[accept(f) for f in fronts]
assert all(accept(f)&g for f,g in it.combinations_with_replacement(fronts,2))
def cert(ps): return any(all(any(all(x>=y for x,y in zip(p,q)) for p in ps) for q in f) for f in fronts)
def direct(g,r):
    ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3));cs=[];out=set()
    for v,row in ds.items():
        vs=[4*v+c+1 for c in range(4)]
        cs.append(vs);cs.extend([-a,-b] for a,b in it.combinations(vs,2))
        for w,d in row.items():
            if w>v:cs.extend([-vs[c],-(4*w+c+1)] for c,s in enumerate(S) if d<=s)
    for p in P:
        ext=[]
        for c,(v,s) in enumerate(zip(p,S)):
            ext.extend([-(4*w+c+1)] for w,d in ds[r].items() if d<v)
            if v<s:ext.append([4*w+c+1 for w,d in ds[r].items() if d==v])
        with Glucose3(bootstrap_with=cs+ext) as q:
            if q.solve():out.add(p)
    return out
def edges(g):return sorted(tuple(sorted(e)) for e in g.edges())
def sub(g,es):
    h=g.copy()
    for r,(u,v) in enumerate(es,len(g)):
        h.remove_edge(u,v);h.add_edges_from(((u,r),(v,r)))
    return h
def leaf(s,e):
    g=nx.from_graph6_bytes(s.encode());return sub(g,(e,)),len(g)
lc=leaf('KJ?kcS?QK@?d',(4,7))
h=sub(nx.from_graph6_bytes(b'KIOgcUC_`_?F'),((0,9),(1,2)))
off=len(h);h=nx.disjoint_union(h,lc[0]);h.add_edge(13,off+lc[1])
kids=[leaf('ENqg',(0,3)),lc,(h,12)]
for (g,r),a in zip(kids,allows):
    pp=direct(g,r);assert accept({p for p in pp if p[3]!=0})==a
def attach(g,sites,types):
    h=g.copy()
    for v,i in zip(sites,types):
        k,t=kids[i];off=len(h);h=nx.disjoint_union(h,k);h.add_edge(v,off+t)
    return h
# For an isolated bridge-block vertex with two children, take both child
# roots B and the output A. The nearest C and D are then at distance >=2.
# For a cycle, pair suppression away from its output reduces to C3 or C4.
# Check the cycle witnesses on its central vertices directly, using only
# non-D-root child profiles, even when two child sites are adjacent.
for n in (3,4):
    g=nx.cycle_graph(n);ds=dict(nx.all_pairs_shortest_path_length(g));tested=0
    count=Counter()
    for types in it.product(range(3),repeat=n-1):
        ps=set()
        for w in it.product(range(4),repeat=n):
            if any(w[u]==w[v] and ds[u][v]<=S[w[u]] for u,v in it.combinations(range(n),2)):continue
            profiles=[tuple(min([s]+[ds[r][u] for u,c1 in enumerate(w) if c1==c]) for c,s in enumerate(S)) for r in range(n)]
            if all(profiles[j] in allows[t] for j,t in enumerate(types,1)):ps.add(profiles[0])
        assert cert(ps)
        tested+=1
    print("Cycle length",n,"preserves invariant for all",tested,"ordered child-type assignments",flush=True)

def key(g):
    rows=[]
    for _,ds in nx.all_pairs_shortest_path_length(g):
        row=[[0,0,0] for _ in range(max(ds.values())+1)]
        for v,i in ds.items():
            row[i][0]+=1
            row[i][1]+=sum(ds[w]==i for w in g[v])
            row[i][2]+=3-len(g[v])
        rows.append(tuple(map(tuple,row)))
    return tuple(sorted(rows))
def simple():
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

# In a bridgeless cubic multigraph, a loop forces a bridge. Except for
# the triple edge, a parallel pair has distinct external neighbours:
# a common one would have a bridge for its remaining edge. Reducing the
# pair to a single edge preserves bridgelessness. This proves completeness
# of the following bead expansions from the simple cores and triple edge.
sim=simple()
g=nx.MultiGraph();g.add_edges_from([(0,1)]*3);by={2:[g]};todo={2:[g]}
for n,gs in sim.items():
    bins=defaultdict(list)
    for q in by[n-2]:
        for u,v in set(edges(q)):
            h=q.copy();h.remove_edge(u,v);x,y=n-2,n-1
            h.add_edges_from(((u,x),(x,y),(x,y),(y,v)))
            bucket=bins[key(h)]
            if not any(nx.is_isomorphic(h,f) for f in bucket):bucket.append(h)
    todo[n]=[g for bucket in bins.values() for g in bucket]
    by[n]=todo[n]+[nx.MultiGraph(g) for g in gs if not nx.has_bridges(g)]
print("Multigraph kernel counts (n, all bridgeless, nonsimple):",
      [(n,len(by[n]),len(todo[n])) for n in by],flush=True)

src=r'''
#include <cstdint>
#include <cstring>
using U=uint64_t;
struct E{
 int n,m,N,uv[32][2],cnt[32],lo,hi,out,sites[32],kind[32],ns,root,badmask;
 U a[64],r2[64],r3[64],cross[64],all,bc,bd;
 long long stats[5]{};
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
   U box[]={0,b,b|a[root],b|r2[root]};C&=~box[mc];D&=~box[md];
   if(c==0)A&=~a[root];
   else{if(!(b&C))return false;C&=~r2[root];D&=~cross[root];}
   return sat(all^b,A,B,C,D);
 }
 bool certify(int depth){
   stats[2]++;bc=bd=0;std::memset(cross,0,N*sizeof(U));
   for(int i=0;i<ns;i++){
     int v=sites[i],k=kind[i];U b=1ull<<v;
     if(!k||k==1)bd|=b;
     if(!k||k==2)bc|=b;
     if(!k||k==3){
       U cell=a[v]|b;
       for(U t=cell;t;t&=t-1)cross[ix(t)]|=cell;
     }
   }
   if(pin(0,1,3)||pin(0,2,2)||(pin(0,2,1)&&pin(2,0,3)))return true;
   if(!depth)stats[3]++;
   if(depth==ns)return false;
   for(int k=1;k<=3;k++){
     kind[depth]=k;if(!certify(depth+1))return false;
   }
   kind[depth]=0;return true;
 }
 void link(int u,int v){a[u]|=1ull<<v;a[v]|=1ull<<u;}
 int site(){int v=N++;sites[ns++]=v;return v;}
 bool check(int code){
   std::memset(a,0,sizeof(a));N=n;ns=0;root=N++;
   int u=uv[out][0],v=uv[out][1];
   if(lo){int p=site();link(u,p);u=p;}
   if(hi){int p=site();link(v,p);v=p;}
   link(u,root);link(root,v);
   int x=code,w=1;
   for(int j=0;j<m;j++){
     int k=cnt[j]-(j==out),s=x%(k+1);x/=k+1;
     u=uv[j][0];v=uv[j][1];
     if(s<k)link(u,v);
     if(k==2&&s==1)w*=2;
     if(k==3&&(s==1||s==2))w*=3;
     for(int i=0;i<s;i++){int p=site();link(u,p);link(v,p);}
   }
   all=(1ull<<N)-1;
   for(int v=0;v<N;v++){
     U s=a[v];for(U t=a[v];t;t&=t-1)s|=a[ix(t)];r2[v]=s;
   }
   for(int v=0;v<N;v++){
     U s=r2[v];for(U t=a[v];t;t&=t-1)s|=r2[ix(t)];r3[v]=s;
   }
   stats[0]++;stats[1]+=w;std::memset(kind,0,ns*sizeof(int));return certify(0);
 }
};
extern "C" int run(int n,int m,int *edges,int out,int l,int h,long long *stats,int *bad){
 E g{};g.n=n;g.m=m;g.out=out;g.lo=l;g.hi=h;
 int end=1;
 for(int i=0;i<m;i++){
   g.uv[i][0]=edges[3*i];g.uv[i][1]=edges[3*i+1];g.cnt[i]=edges[3*i+2];end*=g.cnt[i]+1-(i==out);
 }
 int hit=0;
 for(int i=0;i<end;i++)if(!g.check(i)){
   bad[0]=i;bad[1]=g.ns;for(int j=0;j<g.ns;j++)bad[2+j]=g.kind[j];hit=1;break;
 }
 for(int i=0;i<5;i++)stats[i]=g.stats[i];return hit;
}
'''
def configs(g,es):
    esidx={e:i for i,e in enumerate(es)}
    aut=list(nx.algorithms.isomorphism.MultiGraphMatcher(g,g).isomorphisms_iter())
    seen=set()
    for j,(u,v) in enumerate(es):
        for a,b in it.product(range(2),repeat=2):
            if (j,a,b) in seen:continue
            orb=set()
            for f in aut:
                p,q=f[u],f[v]
                if p<q:orb.add((esidx[p,q],a,b))
                else:orb.add((esidx[q,p],b,a))
            seen.update(orb);yield j,a,b,len(orb)*g.number_of_edges(u,v)
    assert len(seen)==4*len(es)
def realize(g,es,out,l,h,code,ts):
    central=nx.Graph();central.add_nodes_from(range(len(g)+1));root=len(g);sites=[]
    def site():
        v=len(central);central.add_node(v);sites.append(v);return v
    u,v=es[out]
    if l:p=site();central.add_edge(u,p);u=p
    if h:p=site();central.add_edge(v,p);v=p
    central.add_edges_from(((u,root),(v,root)))
    for i,(u,v) in enumerate(es):
        k=g.number_of_edges(u,v)-(i==out);s=code%(k+1);code//=k+1
        if s<k:central.add_edge(u,v)
        for _ in range(s):
            p=site();central.add_edges_from(((u,p),(p,v)))
    assert code==0 and len(ts)==len(sites)
    return attach(central,sites,[t-1 for t in ts]),root

with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/'m.cpp').write_text(src)
    subprocess.run([shutil.which("c++"),"-std=c++11","-O3","-shared","-fPIC",str(path/'m.cpp'),"-o",str(path/'m.so')],check=True)
    lib=ct.CDLL(str(path/'m.so'));I=ct.c_int;L=ct.c_longlong;IP=ct.POINTER(I)
    lib.run.argtypes=[I,I,IP,I,I,I,ct.POINTER(L),IP];lib.run.restype=I
    grand=Counter();outside=None
    for n,gs in todo.items():
        total=Counter();done=0
        for g in gs:
            es=sorted(set(edges(g)));ar=(I*(3*len(es)))(*(v for e in es for v in (*e,g.number_of_edges(*e))))
            for j,a,b,wt in configs(g,es):
                st=(L*5)();bad=(I*36)()
                hit=lib.run(n,len(es),ar,j,a,b,st,bad)
                total["scanned"]+=st[0];total["normalized placements"]+=wt*st[1]
                total["branched scans"]+=st[3]
                if hit:
                    ts=list(bad[2:2+bad[1]]);H,r=realize(g,es,j,a,b,bad[0],ts);ps=direct(H,r)
                    outside=(H,r,ps)
                    print("Sufficient bound failed; actual sewn graph6/root:",nx.to_graph6_bytes(H,header=False).strip().decode(),r,
                          "profiles",sorted(ps),"actually outside",not cert(ps),flush=True)
                    break
            if outside:break
            done+=1
            if time.monotonic()-start>255:break
        print("Order",n,"complete nonsimple kernels",done,"of",len(gs),dict(total),
              "elapsed",round(time.monotonic()-start,1),flush=True)
        if done!=len(gs):break
        m=3*n//2
        assert total["normalized placements"]==done*4*m*2**(m-1)
        grand.update(total)
    print("Total completed nonsimple kernel counts:",dict(grand),flush=True)
    if outside:
        H,r,ps=outside
        for g,v in kids+[(H,r)]:
            if not accept(ps)&direct(g,v):
                J=nx.disjoint_union(H,g);J.add_edge(r,len(H)+v)
                assert not direct(J,r)
                print("Verified incompatible join, graph6:",nx.to_graph6_bytes(J,header=False).strip().decode(),flush=True)
                break
    else:print("No outside type or incompatible pair.",flush=True)
```
