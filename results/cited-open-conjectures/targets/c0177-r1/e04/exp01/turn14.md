```python
import ctypes as ct
import hashlib, itertools as it, math, shutil, subprocess, tempfile, time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
from pysat.solvers import Glucose3

# Finish the 25 remaining order-12 nonsimple bridge-block kernels.
# Reconstruct the previous enumeration order, checking both its weighted
# prefix count and its independently computed symmetry-reduced prefix count.
start=time.monotonic()
def edges(g): return sorted(tuple(sorted(e)) for e in g.edges())
def sub(g,es):
    h=g.copy()
    for r,(u,v) in enumerate(es,len(g)):
        h.remove_edge(u,v);h.add_edges_from(((u,r),(v,r)))
    return h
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
            if not any(nx.is_isomorphic(h,q) for q in b): b.append(h)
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
assert [len(x) for x in todo.values()]==[1,1,3,11,48,284]
def configs(g,es):
    ix={e:i for i,e in enumerate(es)}
    aut=list(nx.algorithms.isomorphism.MultiGraphMatcher(g,g).isomorphisms_iter())
    seen=set()
    for j,(u,v) in enumerate(es):
        for a,b in it.product(range(2),repeat=2):
            if (j,a,b) in seen:continue
            orb=set()
            for f in aut:
                p,q=f[u],f[v]
                if p<q:orb.add((ix[p,q],a,b))
                else:orb.add((ix[q,p],b,a))
            seen.update(orb);yield j,a,b,len(orb)*g.number_of_edges(u,v)
    assert len(seen)==4*len(es)
prefix=Counter(); jobs=[]
for index,g in enumerate(todo[12]):
    es=sorted(set(edges(g)));mult=[g.number_of_edges(*e) for e in es]
    for j,a,b,w in configs(g,es):
        tests=math.prod(t+1-(i==j) for i,t in enumerate(mult))
        if index<259:
            prefix["scans"]+=tests;prefix["normalized"]+=w*(1<<17)
        else:jobs.append((index,es,mult,j,a,b,w,tests))
assert (prefix["scans"],prefix["normalized"])==(845866592,2444230656),prefix
print("Matched preceding 259-kernel prefix:",dict(prefix),"remaining kernels",len(todo[12])-259,
      "remaining scans",sum(job[-1] for job in jobs),flush=True)

src=r'''
#include <cstdint>
#include <cstring>
using U=uint64_t;
struct T{
 int m,uv[32][3],rootedge,l,r,n,site[32],ns,type[32],source;
 U e[64],c2[64],c3[64],mixed[64],all,bc,bd;
 long long queries=0,branched=0;
 static int ix(U a){return __builtin_ctzll(a);}
 void join(int u,int v){e[u]|=1ull<<v;e[v]|=1ull<<u;}
 int newsite(){site[ns++]=n;return n++;}
 bool solve(U u,U A,U B,U C,U D){
   if(!u)return true;
   if(u&~(A|B|C|D))return false;
   U l=A|B,h=C|D,ab=A&B,cd=C&D;
   U z=u&~(ab|cd|(l&h));
   if(!z)z=u&~((ab&h)|(cd&l));
   if(!z)z=u&~(ab&cd);
   if(!z)z=u;
   U b=z&-z,w=u^b;int v=ix(b);
   return ((b&A)&&solve(w,A&~e[v],B,C,D)) ||
          ((b&B)&&solve(w,A,B&~e[v],C,D)) ||
          ((b&C)&&solve(w,A,B,C&~c2[v],D&~mixed[v])) ||
          ((b&D)&&solve(w,A,B,C&~mixed[v],D&~c3[v]));
 }
 bool pin(bool low,int mc,int md){
   U b=1ull<<source,ball[]={0,b,b|e[source],b|c2[source]};
   U A=all,C=all&~(bc|ball[mc]),D=all&~(bd|ball[md]);
   if(low)A&=~e[source];
   else{if(!(b&C))return false;C&=~c2[source];D&=~mixed[source];}
   return solve(all^b,A,all,C,D);
 }
 bool certify(int depth){
   queries++;bc=bd=0;std::memset(mixed,0,n*sizeof(U));
   for(int i=0;i<ns;i++){
     U b=1ull<<site[i];int t=type[i];
     if(!t||t==1)bd|=b;
     if(!t||t==2)bc|=b;
     if(!t||t==3){
       U cell=b|e[site[i]];
       for(U a=cell;a;a&=a-1)mixed[ix(a)]|=cell;
     }
   }
   if(pin(true,1,3)||pin(true,2,2)||(pin(true,2,1)&&pin(false,0,3)))return true;
   if(!depth)branched++;
   if(depth==ns)return false;
   for(int t=1;t<=3;t++){type[depth]=t;if(!certify(depth+1))return false;}
   type[depth]=0;return true;
 }
 bool check(int code){
   n=13;ns=0;source=12;std::memset(e,0,sizeof(e));std::memset(type,0,sizeof(type));
   int u=uv[rootedge][0],v=uv[rootedge][1];
   if(l){int p=newsite();join(u,p);u=p;}
   if(r){int p=newsite();join(v,p);v=p;}
   join(u,source);join(source,v);
   for(int j=0;j<m;j++){
     int k=uv[j][2]-(j==rootedge),s=code%(k+1);code/=k+1;
     u=uv[j][0];v=uv[j][1];
     if(k>s)join(u,v);
     while(s--){int p=newsite();join(u,p);join(p,v);}
   }
   all=(1ull<<n)-1;
   for(int v=0;v<n;v++){U a=e[v];for(U t=e[v];t;t&=t-1)a|=e[ix(t)];c2[v]=a;}
   for(int v=0;v<n;v++){U a=c2[v];for(U t=e[v];t;t&=t-1)a|=c2[ix(t)];c3[v]=a;}
   return certify(0);
 }
};
extern "C" int run(int m,int *uv,int j,int l,int r,int end,long long *stats,int *bad){
 T t{};t.m=m;t.rootedge=j;t.l=l;t.r=r;std::memcpy(t.uv,uv,3*m*sizeof(int));
 for(int i=0;i<end;i++)if(!t.check(i)){
   bad[0]=i;bad[1]=t.ns;for(int z=0;z<t.ns;z++)bad[2+z]=t.type[z];return 1;
 }
 stats[0]=t.queries;stats[1]=t.branched;return 0;
}
'''
S=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
def direct(g,r):
    ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3));cs=[];out=set()
    for v,row in ds.items():
        vs=[4*v+c+1 for c in range(4)];cs.append(vs)
        cs.extend([-a,-b] for a,b in it.combinations(vs,2))
        for w,d in row.items():
            if w>v:cs.extend([-vs[c],-(4*w+c+1)] for c,s in enumerate(S) if d<=s)
    for p in P:
        ext=[]
        for c,(v,s) in enumerate(zip(p,S)):
            ext.extend([-(4*w+c+1)] for w,d in ds[r].items() if d<v)
            if v<s:ext.append([4*w+c+1 for w,d in ds[r].items() if d==v])
        with Glucose3(bootstrap_with=cs+ext) as q:
            if q.solve():out.add(p)
    return out,cs
def leaf(s,e):
    g=nx.from_graph6_bytes(s.encode());return sub(g,(e,)),len(g)
lc=leaf('KJ?kcS?QK@?d',(4,7))
h=sub(nx.from_graph6_bytes(b'KIOgcUC_`_?F'),((0,9),(1,2)))
off=len(h);h=nx.disjoint_union(h,lc[0]);h.add_edge(13,off+lc[1])
kids=[leaf('ENqg',(0,3)),lc,(h,12)]
def real(es,mult,j,a,b,code,ts):
    h=nx.Graph();h.add_nodes_from(range(13));sites=[]
    def site():
        k=len(h);h.add_node(k);sites.append(k);return k
    u,v=es[j]
    if a:k=site();h.add_edge(k,u);u=k
    if b:k=site();h.add_edge(k,v);v=k
    h.add_edges_from(((u,12),(12,v)))
    for i,((u,v),t) in enumerate(zip(es,mult)):
        t-=i==j;s=code%(t+1);code//=t+1
        if s<t:h.add_edge(u,v)
        for _ in range(s):
            k=site();h.add_edges_from(((u,k),(k,v)))
    assert not code and len(ts)==len(sites)
    for k,i in zip(sites,ts):
        g,r=kids[i-1];off=len(h);h=nx.disjoint_union(h,g);h.add_edge(k,off+r)
    return h,12

tally=Counter();hit=None
with tempfile.TemporaryDirectory() as td:
    d=Path(td);(d/'e.cpp').write_text(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++11","-shared","-fPIC",str(d/'e.cpp'),"-o",str(d/'e.so')],check=True)
    lib=ct.CDLL(str(d/'e.so'));I=ct.c_int;L=ct.c_longlong;IP=ct.POINTER(I)
    lib.run.argtypes=[I,IP,I,I,I,I,ct.POINTER(L),IP];lib.run.restype=I
    for index,es,ms,j,a,b,w,tests in jobs:
        flat=(I*(3*len(es)))(*(v for e,t in zip(es,ms) for v in (*e,t)));st=(L*2)();bad=(I*36)()
        if lib.run(len(es),flat,j,a,b,tests,st,bad):
            h,r=real(es,ms,j,a,b,bad[0],list(bad[2:2+bad[1]]));ps,_=direct(h,r);hit=(h,r,ps)
            print("Lower bound failed on",index,"rooted graph6",nx.to_graph6_bytes(h,header=False).strip().decode(),r,"actual profiles",sorted(ps),flush=True)
            break
        tally.update(scans=tests,normalized=w*(1<<17),queries=st[0],branched=st[1])
print("Suffix result",dict(tally),"elapsed",round(time.monotonic()-start,1),flush=True)
if hit:
    h,r,ps=hit
    for g,t in kids+[(h,r)]:
        other,_=direct(g,t)
        if any(all(x+1+y>s for x,y,s in zip(p,q,S)) for p in ps for q in other):continue
        J=nx.disjoint_union(h,g);J.add_edge(r,len(h)+t);ans,cs=direct(J,r);assert not ans
        with Glucose3(bootstrap_with=cs,with_proof=True) as q:
            assert not q.solve()
            print("Joined UNSAT graph6",nx.to_graph6_bytes(J,header=False).strip().decode(),"proof length",len(q.get_proof()),flush=True)
        break
else:
    assert prefix["normalized"]+tally["normalized"]==284*4*18*2**17
    expected=sum(len(gs)*4*(3*n//2)*2**(3*n//2-1) for n,gs in todo.items())
    print("All nonsimple kernels through 12:",sum(map(len,todo.values())),"normalized placements",expected)
    print("All bridgeless kernels through 12:",sum(map(len,by.values())),
          "normalized placements",sum(len(gs)*4*(3*n//2)*2**(3*n//2-1) for n,gs in by.items()))
    print("Min order of an unresolved bridge-block kernel:",14)
```
