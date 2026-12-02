```python
import ctypes as ct
import itertools as it
import math, shutil, subprocess, tempfile, time
from pathlib import Path
import networkx as nx
from pysat.solvers import Glucose3

# Test every nonempty subset of edges, not just sets of size 2 or 3:
# one subdivided edge is the output and all others carry arbitrary children.
# A child imposes one of three inclusion-minimal acceptance sets on its port.
# Their local forms are: no D at the port; no C at the port; or no C and D
# simultaneously in its closed neighbourhood. Their intersection is a valid
# sufficient restriction for ANY child. Branch only when that bound fails.
start=time.monotonic()
S=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
def accept(m):
    return sum(1<<j for j,q in enumerate(P)
               if any(m>>i&1 and all(a+b+1>s for a,b,s in zip(p,q,S)) for i,p in enumerate(P)))
def local(p,t):
    return (p[3]!=0 if t==1 else p[2]!=0 if t==2 else not(p[2]<=1 and p[3]<=1))
assert tuple(sum(1<<i for i,p in enumerate(P) if local(p,t)) for t in (1,2,3))==(32767,102399,94142)
def down(m):
    return sum(1<<j for j,q in enumerate(P)
               if any(m>>i&1 and all(x>=y for x,y in zip(p,q)) for i,p in enumerate(P)))
F=(455,1755,127561)
assert F==tuple(down(m) for m in (1<<2|1<<8,1<<4|1<<10,1<<3|1<<9|1<<14|1<<16))
def good(m): return any(down(m)&f==f for f in F)

src=r'''
#include <cstdint>
#include <cstring>
#include <algorithm>
using U=uint64_t;
struct Engine{
 int n,m,N,edge[32][2],map[32],out,root,kind[32],failroot=-1,failmask=0,rule;
 U base[64]{},a[64],r2[64],r3[64],cross[64],all,ports,banC,banD;
 long long count[8]{};
 static int ix(U x){return __builtin_ctzll(x);}
 bool sat(U u,U A,U B,U C,U D){
   if(!u)return true;
   if(u&~(A|B|C|D))return false;
   U l=A|B,h=C|D,ab=A&B,cd=C&D;
   U cand=u&~(ab|cd|(l&h));
   if(!cand)cand=u&~((ab&h)|(cd&l));
   if(!cand)cand=u&~(ab&cd);
   if(!cand)cand=u;
   U b=cand&-cand,w=u^b;int v=ix(b);
   return ((A&b)&&sat(w,A&~a[v],B,C,D)) ||
          ((B&b)&&sat(w,A,B&~a[v],C,D)) ||
          ((C&b)&&sat(w,A,B,C&~r2[v],D&~cross[v])) ||
          ((D&b)&&sat(w,A,B,C&~cross[v],D&~r3[v]));
 }
 bool pin(int c,int minC,int minD){
   U b=1ull<<root,A=all,B=all,C=all&~banC,D=all&~banD;
   U ball[4]={0,b,b|a[root],b|r2[root]};
   C&=~ball[minC];D&=~ball[minD];
   if(c==0)A&=~a[root];
   if(c==2){if(!(C&b))return false; C&=~r2[root];D&=~cross[root];}
   if(c==3){if(!(D&b))return false; D&=~r3[root];C&=~cross[root];}
   return sat(all^b,A,B,C,D);
 }
 bool test(){
   banC=banD=0;std::memset(cross,0,sizeof(cross));
   for(U q=ports&~(1ull<<out);q;q&=q-1){
     int e=ix(q),k=kind[e],v=map[e];U b=1ull<<v;
     if(!k || k==1)banD|=b;
     if(!k || k==2)banC|=b;
     if(!k || k==3){
       U cell=a[v]|b;
       for(U t=cell;t;t&=t-1)cross[ix(t)]|=cell;
     }
   }
   if(pin(0,1,3)){rule=0;return true;}
   if(pin(0,2,2)){rule=1;return true;}
   if(pin(0,2,1)&&pin(2,0,3)&&pin(3,2,0)){rule=2;return true;}
   return false;
 }
 bool certify(U remaining,bool initial){
   count[2]++;
   if(test()){count[4+rule]++;return true;}
   if(initial)count[3]++;
   if(!remaining)return false;
   int e=ix(remaining);
   for(int k=1;k<=3;k++){
     kind[e]=k;
     if(!certify(remaining^(1ull<<e),false))return false;
   }
   kind[e]=0;return true;
 }
 bool scan(int x){
   N=n;ports=x;std::memcpy(a,base,sizeof(a));
   for(U q=ports;q;q&=q-1){
     int e=ix(q),u=edge[e][0],v=edge[e][1],r=N++;map[e]=r;
     a[u]^=(1ull<<v)|(1ull<<r);a[v]^=(1ull<<u)|(1ull<<r);
     a[r]=(1ull<<u)|(1ull<<v);
   }
   all=(1ull<<N)-1;
   for(int v=0;v<N;v++){
     U s=a[v];for(U t=a[v];t;t&=t-1)s|=a[ix(t)];r2[v]=s;
   }
   for(int v=0;v<N;v++){
     U s=r2[v];for(U t=a[v];t;t&=t-1)s|=r2[ix(t)];r3[v]=s;
   }
   count[0]++;
   for(U q=ports;q;q&=q-1){
     out=ix(q);root=map[out];std::memset(kind,0,sizeof(kind));count[1]++;
     if(!certify(ports^(1ull<<out),true)){failroot=out;failmask=x;return false;}
   }
   return true;
 }
};
extern "C" int run(int n,int m,int *edges,int first,int end,long long *stats,int *bad){
 Engine g{};g.n=n;g.m=m;
 for(int e=0;e<m;e++){
   int u=edges[2*e],v=edges[2*e+1];g.edge[e][0]=u;g.edge[e][1]=v;
   g.base[u]|=1ull<<v;g.base[v]|=1ull<<u;
 }
 for(int x=first;x<end;x++)if(!g.scan(x))break;
 for(int i=0;i<8;i++)stats[i]+=g.count[i];
 if(g.failroot<0)return 0;
 bad[0]=g.failmask;bad[1]=g.failroot;for(int e=0;e<m;e++)bad[2+e]=g.kind[e];
 return 1;
}
'''
def ung(s): return nx.from_graph6_bytes(s.encode())
def edges(g): return sorted(tuple(sorted(e)) for e in g.edges())
def sub(g,es):
    h=g.copy()
    for r,(u,v) in enumerate(es,len(g)):
        h.remove_edge(u,v);h.add_edges_from(((r,u),(r,v)))
    return h
def build(tree):
    s,es,kids=tree;g=ung(s);n=len(g);h=sub(g,es)
    for i,kid in enumerate(kids,1):
        f,r=build(kid);off=len(h);h=nx.disjoint_union(h,f);h.add_edge(n+i,off+r)
    return h,n
def form(g):
    cs=[];D=dict(nx.all_pairs_shortest_path_length(g,cutoff=3))
    for u,row in D.items():
        vs=[4*u+c+1 for c in range(4)]
        cs.append(vs);cs.extend([-a,-b] for a,b in it.combinations(vs,2))
        for v,d in row.items():
            if v>u:cs.extend([-vs[c],-(4*v+c+1)] for c,s in enumerate(S) if d<=s)
    return cs,D
def mask(g,r):
    cs,ds=form(g);out=0
    for i,p in enumerate(P):
        ext=[]
        for c,(v,s) in enumerate(zip(p,S)):
            ext.extend([-(4*w+c+1)] for w,d in ds[r].items() if d<v)
            if v<s:ext.append([4*w+c+1 for w,d in ds[r].items() if d==v])
        with Glucose3(bootstrap_with=cs+ext) as q:
            if q.solve():out|=1<<i
    return out
lC=('KJ?kcS?QK@?d',((4,7),),())
child={1:('ENqg',((0,3),),()),2:lC,3:('KIOgcUC_`_?F',((0,9),(1,2)),(lC,))}
assert [accept(mask(*build(child[t]))) for t in (1,2,3)]==[32767,102399,94142]
cores=['C~','ENqg','GFQkRC','IFOkPECOW','KIOgcUC_`_?F','KJ?kcS?QK@?d','KJ?g_UC_kAH@',
       'IIOkcUCKG','IJOKcUCHG','IIQgcUAKG','IJQcCSQBG','IJ_GYM_cG','IL_GYM_SG']
assert nx.is_isomorphic(ung(cores[3]),nx.petersen_graph())
outside=[]
with tempfile.TemporaryDirectory() as td:
    d=Path(td);(d/'engine.cpp').write_text(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++11","-shared","-fPIC",str(d/'engine.cpp'),"-o",str(d/'e.so')],check=True)
    lib=ct.CDLL(str(d/'e.so'));I=ct.c_int;L=ct.c_longlong
    lib.run.argtypes=[I,I,ct.POINTER(I),I,I,ct.POINTER(L),ct.POINTER(I)]
    lib.run.restype=I
    for s in cores:
        g=ung(s);es=edges(g);m=len(es);n=len(g);assert m+n<64
        flat=(I*(2*m))(*(v for e in es for v in e));stat=(L*8)();bad=(I*(m+2))()
        complete=True
        for first in range(1,1<<m,512):
            if time.monotonic()-start>235:
                complete=False;break
            hit=lib.run(n,m,flat,first,min(first+512,1<<m),stat,bad)
            if hit:
                x,r=bad[0],bad[1];others=[e for e in range(m) if x>>e&1 and e!=r]
                rec=(s,(es[r],)+tuple(es[e] for e in others),tuple(child[bad[2+e]] for e in others))
                h,v=build(rec);mout=mask(h,v);assert not good(mout)
                print("Verified outside invariant:",len(h),mout,accept(mout),"root profiles",
                      [p for i,p in enumerate(P) if mout>>i&1],"recipe",rec,flush=True)
                outside.append((mout,rec));complete=False;break
        print("Core",s,"complete",complete,"subsets",stat[0],"rooted placements",stat[1],
              "queries",stat[2],"placements needing actual child classes",stat[3],
              "successful bounds by frontier",list(stat[4:7]),"elapsed",round(time.monotonic()-start,1),flush=True)
        if complete:
            assert stat[0]==(1<<m)-1 and stat[1]==m*(1<<(m-1))
            print("Certified actual assignments on rooted placements, prior to symmetries:",m*4**(m-1),flush=True)
        if not complete:break
pool=outside+[(mask(*build(t)),t) for t in child.values()]
for (m,t),(j,u) in it.combinations_with_replacement(pool,2):
    if not accept(m)&j:
        h,r=build(t);f,v=build(u);G=nx.disjoint_union(h,f);G.add_edge(r,len(h)+v)
        with Glucose3(bootstrap_with=form(G)[0],with_proof=True) as q:
            assert not q.solve()
            print("UNSAT graph6",nx.to_graph6_bytes(G,header=False).strip().decode(),"proof length",len(q.get_proof()),flush=True)
        break
else:
    print("No incompatible pair; outside-invariant masks:",[m for m,t in outside],flush=True)
```
