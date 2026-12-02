```python
import ctypes as ct
import itertools as it
import math, os, shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
from pysat.solvers import Glucose3

start=time.monotonic()
S=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
ALL=(1<<17)-1
K=[sum(1<<j for j,q in enumerate(P) if all(x+y+1>s for x,y,s in zip(p,q,S))) for p in P]
def ids(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def accept(m):
    a=0
    for i in ids(m): a |= K[i]
    return a
def edges(g): return sorted(tuple(sorted(e)) for e in g.edges())
def ung(s): return nx.from_graph6_bytes(s.encode())
def g6(g):
    h=nx.Graph(); h.add_nodes_from(range(len(g))); h.add_edges_from(g.edges())
    return nx.to_graph6_bytes(h,header=False).strip().decode()
def sub(g,es):
    h=g.copy()
    for r,(u,v) in enumerate(es,len(g)):
        h.remove_edge(u,v); h.add_edges_from(((u,r),(v,r)))
    return h
def build(tree):
    s,es,kids=tree; g=ung(s); n=len(g); h=sub(g,es)
    for i,kid in enumerate(kids,1):
        f,r=build(kid); off=len(h)
        h=nx.disjoint_union(h,f); h.add_edge(n+i,off+r)
    return h,n
def cnf(g):
    out=[]
    for v,ds in nx.all_pairs_shortest_path_length(g,cutoff=3):
        vs=[4*v+c+1 for c in range(4)]
        out.append(vs); out.extend([-a,-b] for a,b in it.combinations(vs,2))
        for w,d in ds.items():
            if w>v: out.extend([-vs[c],-(4*w+c+1)] for c,s in enumerate(S) if d<=s)
    return out
def direct(tree):
    g,r=build(tree); base=cnf(g); ds=nx.single_source_shortest_path_length(g,r)
    mask=0
    for j,p in enumerate(P):
        extra=[]
        for c,(v,s) in enumerate(zip(p,S)):
            extra.extend([-(4*w+c+1)] for w,d in ds.items() if d<v)
            if v<s: extra.append([4*w+c+1 for w,d in ds.items() if d==v])
        with Glucose3(bootstrap_with=base+extra) as q:
            if q.solve(): mask|=1<<j
    return mask

# Independent engine: enumerate actual colourings by bit-parallel domain
# propagation, then contract the joint port-profile relation with child sets.
src=r'''
#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstring>
using U=uint32_t;
struct Engine {
 int n,m,k,L,ep[32][2],ei[3],sz[17],best[131072],used[131072],nu=0,*ans;
 U a[32],near2[32],near3[32],base[32],alpha[17],bot,rel[3][17][17];
 static int ix(U x){return __builtin_ctz(x);}
 static int sw(int p){return p<6?p+6:p<12?p-6:p;}
 void solve(U u,U A,U B,U C,U D,U aa,U cc,U dd){
   if(!u){
     int p[3];
     for(int i=0;i<k;i++){
       int v=n+i; U b=1u<<v;
       int dc=(dd&a[v])?1:(dd&near2[v])?2:3, cfar=!(cc&a[v]);
       p[i]=(b&dd)?15+cfar:(b&cc)?11+dc:((b&aa)?0:6)+3*cfar+dc-1;
     }
     for(int t=0;t<2;t++){
       if(k==2){
         rel[0][p[1]][0]|=1u<<p[0]; rel[1][p[0]][0]|=1u<<p[1];
       }else{
         rel[0][p[1]][p[2]]|=1u<<p[0];
         rel[1][p[0]][p[2]]|=1u<<p[1];
         rel[2][p[0]][p[1]]|=1u<<p[2];
       }
       for(int i=0;i<k;i++)p[i]=sw(p[i]);
     }
     return;
   }
   if(u&~(A|B|C|D))return;
   U l=A|B,h=C|D,ab=A&B,cd=C&D;
   U c=u&~(ab|cd|(l&h));
   if(!c)c=u&~((ab&h)|(cd&l));
   if(!c)c=u&~(ab&cd);
   if(!c)c=u;
   U b=c&-c; int v=ix(b); U w=u^b;
   if(A&b)solve(w,A&~a[v],B,C,D,aa|b,cc,dd);
   if((B&b)&&aa)solve(w,A,B&~a[v],C,D,aa,cc,dd);
   if(C&b)solve(w,A,B,C&~near2[v],D,aa,cc|b,dd);
   if(D&b)solve(w,A,B,C,D&~near3[v],aa,cc,dd|b);
 }
 void save(U mask,int j,int h,int i,int x,int y){
   int cost=n+k+sz[x]+(k==3?sz[y]:0);
   if(cost>=best[mask])return;
   if(best[mask]==INT_MAX)used[nu++]=mask;
   best[mask]=cost;
   int *z=ans+8*mask;
   z[0]=mask;z[1]=cost;z[2]=k;z[3]=ei[j];z[4]=ei[h];
   z[5]=k==3?ei[i]:-1;z[6]=x;z[7]=y;
 }
 void placement(){
   int N=n+k; U all=(1u<<N)-1;
   std::memcpy(a,base,sizeof(a));
   for(int i=0;i<k;i++){
     int x=ep[ei[i]][0],y=ep[ei[i]][1],r=n+i;
     a[x]^=(1u<<y)|(1u<<r);a[y]^=(1u<<x)|(1u<<r);a[r]=(1u<<x)|(1u<<y);
   }
   for(int i=0;i<N;i++){
     U s=a[i];for(U t=a[i];t;t&=t-1)s|=a[ix(t)];
     near2[i]=s;
   }
   for(int i=0;i<N;i++){
     U s=near2[i];for(U t=a[i];t;t&=t-1)s|=near2[ix(t)];
     near3[i]=s;
   }
   std::memset(rel,0,sizeof(rel));
   solve(all,all,all,all,all,0,0,0);
   int zmin=std::min_element(sz,sz+L)-sz;
   for(int j=0;j<k;j++){
     int h=(j==0?1:0),i=(j==2?1:2);
     U lo=0,hi=0;
     for(int x=0;x<17;x++){
       if(k==2){hi|=rel[j][x][0];if(bot>>x&1)lo|=rel[j][x][0];}
       else for(int y=0;y<17;y++){
         hi|=rel[j][x][y];if((bot>>x&1)&&(bot>>y&1))lo|=rel[j][x][y];
       }
     }
     if(lo==hi){save(lo,j,h,i,zmin,zmin);continue;}
     for(int x=0;x<L;x++){
       U tmp[17]={};
       for(U t=alpha[x];t;t&=t-1){
         U *rr=rel[j][ix(t)];
         if(k==2)tmp[0]|=rr[0];
         else for(int y=0;y<17;y++)tmp[y]|=rr[y];
       }
       if(k==2){save(tmp[0],j,h,i,x,0);continue;}
       for(int y=0;y<L;y++){
         U mask=0;
         for(U t=alpha[y];t;t&=t-1)mask|=tmp[ix(t)];
         save(mask,j,h,i,x,y);
       }
     }
   }
 }
};
extern "C" int run(int n,int m,int *edges,int L,int *alpha,int *sizes,int *out){
 Engine *e=new Engine();e->n=n;e->m=m;e->L=L;e->bot=131071;
 std::fill(e->best,e->best+131072,INT_MAX);
 for(int j=0;j<L;j++){e->alpha[j]=alpha[j];e->bot&=alpha[j];e->sz[j]=sizes[j];}
 for(int j=0;j<m;j++){
   int x=edges[2*j],y=edges[2*j+1];e->ep[j][0]=x;e->ep[j][1]=y;
   e->base[x]|=1u<<y;e->base[y]|=1u<<x;
 }
 e->ans=new int[8*131072];
 for(int a=0;a<m;a++)for(int b=a+1;b<m;b++){
   e->ei[0]=a;e->ei[1]=b;e->k=2;e->placement();
   e->k=3;for(int c=b+1;c<m;c++){e->ei[2]=c;e->placement();}
 }
 int count=e->nu;
 for(int j=0;j<count;j++)std::memcpy(out+8*j,e->ans+8*e->used[j],8*sizeof(int));
 delete[] e->ans;delete e;return count;
}
'''
tmp=tempfile.TemporaryDirectory()
d=Path(tmp.name)
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc,"No C++ compiler"
(d/"p.cpp").write_text(src)
subprocess.run([cc,"-std=c++11","-O3","-shared","-fPIC",str(d/"p.cpp"),"-o",str(d/"p.so")],check=True)
lib=ct.CDLL(str(d/"p.so"))
I=ct.c_int; IP=ct.POINTER(I)
lib.run.argtypes=[I,I,IP,I,IP,IP,IP];lib.run.restype=I
def arr(ls): return (I*len(ls))(*ls)
buffer=(I*(8*131072))()
def native(s,child):
    g=ung(s); es=edges(g); al=sorted(child)
    assert len(al)<=17 and len(g)+3<32 and len(es)<=32
    cnt=lib.run(len(g),len(es),arr([x for e in es for x in e]),len(al),
                arr(al),arr([child[a][0] for a in al]),buffer)
    for j in range(cnt):
        m,size,k,r,h,i,x,y=buffer[8*j:8*j+8]
        marks=(es[r],es[h])+((es[i],) if k==3 else ())
        kids=(child[al[x]][1],)+((child[al[y]][1],) if k==3 else ())
        yield m,(size,(s,marks,kids))

def csr(g):
    return tuple(sum(1<<v for v in g[u]) for u in range(len(g)))
def E(A):
    return [(u,v) for u,adj in enumerate(A) for v in ids(adj&~((1<<(u+1))-1))]
def make(A):
    g=nx.Graph();g.add_nodes_from(range(len(A)));g.add_edges_from(E(A)); return g
def flip(A,u,v):
    A[u]^=1<<v;A[v]^=1<<u
def spl(A,es):
    B=list(A)+[0]*len(es)
    for r,(u,v) in enumerate(es,len(A)):
        flip(B,u,v);flip(B,u,r);flip(B,r,v)
    return B
def sig(A):
    rows=[]
    for v in range(len(A)):
        row=[]; f=seen=1<<v
        while f:
            nxt=0; same=0
            for u in ids(f): nxt|=A[u];same+=(A[u]&f).bit_count()
            row.append((f.bit_count(),same));f=nxt&~seen;seen|=f
        rows.append(tuple(row))
    return rows
def extend(by,n):
    bins=defaultdict(list);out=[]
    def add(A):
        rows=sig(A); k=tuple(sorted(rows)); b=bins[k];g=make(A)
        nx.set_node_attributes(g,dict(enumerate(rows)),"s")
        if not any(nx.is_isomorphic(g,h,node_match=lambda a,b:a["s"]==b["s"]) for h in b):
            out.append(tuple(A));b.append(g)
    for A in by[n-2]:
        for es in it.combinations(E(A),2):
            B=spl(A,es);flip(B,n-2,n-1);add(B)
        for v,adj in enumerate(A):
            a,b,c=ids(adj);x,y=n-2,n-1;B=list(A)+[0,0]
            for u,w in [(v,b),(v,c),(v,x),(x,y),(y,v),(x,b),(y,c)]:flip(B,u,w)
            add(B)
    for A in by.get(n-4,[]):
        w,x,y,z=range(n-4,n)
        for a,b in E(A):
            B=list(A)+[0]*4
            for i,j in [(a,b),(a,w),(w,x),(w,y),(x,y),(x,z),(y,z),(z,b)]:flip(B,i,j)
            add(B)
    for i in range(4,(n-2)//2+1,2):
        for A in by[i]:
            for B in by[n-2-i]:
                for e in E(A):
                    L=spl(A,(e,)); off=len(L)
                    for f in E(B):
                        J=L+[v<<off for v in spl(B,(f,))];flip(J,i,n-1);add(J)
    return out

by={4:[csr(nx.complete_graph(4))]}
for n in (6,8,10,12,14): by[n]=extend(by,n)
assert list(map(len,by.values()))==[1,2,5,19,85,509]
extra='''OAOg_SC_kA?C_@W?e???X
O@Og_SC_cAK@_GC?g?G@`
O@Og_UC_GAC@_AS?g?_C`
O@Og_UC?cAA@_CW?g?_@`'''.split()
cores=[g6(make(A)) for gs in by.values() for A in gs]+extra
hard=[s for s in cores if len(ung(s))<=12 or s in extra]
for A in by[14]:
    g=make(A)
    if nx.diameter(g)==3:
        with Glucose3(bootstrap_with=cnf(g)) as q:
            if not q.solve(assumptions=[-(4*v+4) for v in g]):hard.append(g6(g))
assert len(hard)==131
print("Generated internal library",len(cores),"elapsed",round(time.monotonic()-start,1),flush=True)
leaf={1755:('ENqg',(0,3)),26331:('GFQkRC',(0,5)),8647:('KJ?kcS?QK@?d',(4,7)),95183:('KJ?g_UC_kAH@',(4,7)),77563:('C~',(0,1))}
reps={m:(len(ung(s))+1,(s,(e,),())) for m,(s,e) in leaf.items()}
def alphabet(reps):
    child={}
    for m,rec in reps.items():
        a=accept(m)
        if a not in child or rec[0]<child[a][0]: child[a]=rec
    return child
def merge(m,rec):
    if m not in reps or rec[0]<reps[m][0]:reps[m]=rec

# Recover the new restrictive behaviour without assuming its realizability.
child=alphabet(reps)
for s in hard:
    for m,rec in native(s,child): merge(m,rec)
    if 94728 in reps: break
assert 94728 in reps and direct(reps[94728][1])==94728
print("Adjacent-D-forcing mask verified:",reps[94728],"profiles",[P[i] for i in ids(94728)],flush=True)

for depth in range(1,8):
    child=alphabet(reps);out=set();known=set(child);done=0
    print("Round",depth,"child acceptance alphabet",sorted(child),flush=True)
    for i,s in enumerate(cores):
        for m,rec in native(s,child):
            out.add(m);merge(m,rec);a=accept(m)
            if a not in known:
                assert direct(rec[1])==m
                print("New verified acceptance:",a,"excludes",list(ids(ALL^a)),
                      "mask",m,"profiles",[P[j] for j in ids(m)],"tree",rec,flush=True)
                known.add(a)
        done=i+1
        if done%100==0:print("Cores finished",done,"elapsed",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>265:break
    print("Round result: cores",done,"of",len(cores),"exact output masks",len(out),
          "relative to initial alphabet, new:",sorted(known-set(child)),
          "rooted placements",{k:sum(k*math.comb(ung(s).number_of_edges(),k) for s in cores[:done]) for k in (2,3)},
          "elapsed",round(time.monotonic()-start,1),flush=True)
    bad=next(((m,n) for m in reps for n in reps if m<=n and not accept(m)&n),None)
    if bad:
        m,n=bad;L,r=build(reps[m][1]);R,t=build(reps[n][1])
        G=nx.disjoint_union(L,R);G.add_edge(r,len(L)+t)
        with Glucose3(bootstrap_with=cnf(G),with_proof=True) as q:
            assert not q.solve()
            print("JOINED UNSAT",g6(G),"recipes",reps[m],reps[n],"proof steps",len(q.get_proof()),flush=True)
        break
    if known==set(child) or done<len(cores):break
print("Final acceptance exclusions, smallest constructed order and recipe:")
for a,rec in sorted(alphabet(reps).items()):
    print(list(ids(ALL^a)),rec,flush=True)
print("All computed output masks:",sorted(out),flush=True)
tmp.cleanup()
```
