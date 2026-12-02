```python
import ctypes as ct
import itertools as it
import math, shutil, subprocess, tempfile, time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
from pysat.solvers import Glucose3

# Test arbitrary distinct subdivision edges for all cubic cores through
# order 12, and two or three distinct edges for ALL order-14 and -16 cores.
# Only prune on sufficient whole-profile witnesses, never on marginal maxima.
start = time.monotonic()
S = (1,1,2,3)
P = [p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def D(m):
    return sum(1<<j for j,q in enumerate(P)
               if any(all(a>=b for a,b in zip(P[i],q)) for i in bits(m)))
def K(m):
    return sum(1<<j for j,q in enumerate(P)
               if any(all(a+1+b>s for a,b,s in zip(P[i],q,S)) for i in bits(m)))
F=(455,1755,127561)
assert F==tuple(D(m) for m in ((1<<2)|(1<<8),(1<<4)|(1<<10),(1<<3)|(1<<9)|(1<<14)|(1<<16)))
assert [K(f) for f in F]==[102399,32767,94142]
assert all(K(a)&b for a,b in it.combinations_with_replacement(F,2))
def good(m): return any(D(m)&f==f for f in F)

src=r'''
#include <cstdint>
#include <cstring>
using U=uint64_t;
struct E{
 int n,m,N,out,root,uv[32][2],port[32],kind[32],failed=-1,which;
 U base[64]{},a[64],r2[64],r3[64],cross[64],banC,banD,all,marks;
 long long count[7]{};
 static int ix(U b){return __builtin_ctzll(b);}
 bool sat(U u,U A,U B,U C,U D){
   if(!u)return true;
   if(u&~(A|B|C|D))return false;
   U l=A|B,h=C|D,ab=A&B,cd=C&D;
   U z=u&~(ab|cd|(l&h));
   if(!z)z=u&~((ab&h)|(cd&l));
   if(!z)z=u&~(ab&cd);
   if(!z)z=u;
   U b=z&-z,w=u^b;int v=ix(b);
   return ((A&b)&&sat(w,A&~a[v],B,C,D)) ||
          ((B&b)&&sat(w,A,B&~a[v],C,D)) ||
          ((C&b)&&sat(w,A,B,C&~r2[v],D&~cross[v])) ||
          ((D&b)&&sat(w,A,B,C&~cross[v],D&~r3[v]));
 }
 bool pin(int c,int mc,int md){
   U b=1ull<<root,A=all,B=all,C=all&~banC,D=all&~banD;
   U balls[]={0,b,b|a[root],b|r2[root]};
   C&=~balls[mc];D&=~balls[md];
   if(c==0)A&=~a[root];
   if(c==2){if(!(b&C))return false;C&=~r2[root];D&=~cross[root];}
   if(c==3){if(!(b&D))return false;D&=~r3[root];C&=~cross[root];}
   return sat(all^b,A,B,C,D);
 }
 bool certify(U left,bool first){
   count[2]++;banC=banD=0;std::memset(cross,0,N*sizeof(U));
   for(U q=marks&~(1ull<<out);q;q&=q-1){
     int e=ix(q),k=kind[e],v=port[e];U b=1ull<<v;
     if(!k||k==1)banD|=b;
     if(!k||k==2)banC|=b;
     if(!k||k==3){
       U cell=a[v]|b;
       for(U t=cell;t;t&=t-1)cross[ix(t)]|=cell;
     }
   }
   if(pin(0,1,3)){count[4]++;return true;}
   if(pin(0,2,2)){count[5]++;return true;}
   if(pin(0,2,1)&&pin(2,0,3)&&pin(3,2,0)){count[6]++;return true;}
   if(first)count[3]++;
   if(!left)return false;
   int e=ix(left);
   for(int k=1;k<=3;k++){
     kind[e]=k;
     if(!certify(left^(1ull<<e),false))return false;
   }
   kind[e]=0;return true;
 }
 bool check(U mask){
   N=n;marks=mask;std::memcpy(a,base,n*sizeof(U));
   for(U t=mask;t;t&=t-1){
     int e=ix(t),v=uv[e][0],w=uv[e][1],r=N++;port[e]=r;
     a[v]^=(1ull<<w)|(1ull<<r);a[w]^=(1ull<<v)|(1ull<<r);
     a[r]=(1ull<<v)|(1ull<<w);
   }
   all=(1ull<<N)-1;
   for(int v=0;v<N;v++){
     U s=a[v];for(U t=a[v];t;t&=t-1)s|=a[ix(t)];r2[v]=s;
   }
   for(int v=0;v<N;v++){
     U s=r2[v];for(U t=a[v];t;t&=t-1)s|=r2[ix(t)];r3[v]=s;
   }
   count[0]++;
   for(U t=mask;t;t&=t-1){
     out=ix(t);root=port[out];std::memset(kind,0,m*sizeof(int));count[1]++;
     if(!certify(mask^(1ull<<out),true)){failed=out;which=mask;return false;}
   }
   return true;
 }
};
extern "C" int run(int n,int m,int *edges,int any,long long *stats,int *bad){
 E g{};g.n=n;g.m=m;
 for(int i=0;i<m;i++){
   int u=edges[2*i],v=edges[2*i+1];g.uv[i][0]=u;g.uv[i][1]=v;
   g.base[u]|=1ull<<v;g.base[v]|=1ull<<u;
 }
 if(any){
   for(int mask=1;mask<(1<<m);mask++)if(!g.check(mask))break;
 }else{
   for(int i=0;i<m&&g.failed<0;i++)for(int j=i+1;j<m&&g.failed<0;j++){
     int t=(1<<i)|(1<<j);if(!g.check(t))break;
     for(int k=j+1;k<m;k++)if(!g.check(t|(1<<k)))break;
   }
 }
 for(int i=0;i<7;i++)stats[i]+=g.count[i];
 if(g.failed<0)return 0;
 bad[0]=g.which;bad[1]=g.failed;
 for(int i=0;i<m;i++)bad[i+2]=g.kind[i];return 1;
}
'''

def edges(A):
    return [(v,w) for v,row in enumerate(A) for w in bits(row&~((1<<(v+1))-1))]
def asgraph(A):
    g=nx.Graph(); g.add_nodes_from(range(len(A))); g.add_edges_from(edges(A)); return g
def asrows(g):
    return tuple(sum(1<<v for v in g[i]) for i in range(len(g)))
def flip(A,u,v):
    A[u]^=1<<v; A[v]^=1<<u
def sub(A,es):
    B=list(A)+[0]*len(es)
    for r,(u,v) in enumerate(es,len(A)):
        flip(B,u,v);flip(B,u,r);flip(B,r,v)
    return B
def signatures(A):
    rows=[]
    for i in range(len(A)):
        f=seen=1<<i; row=[]
        while f:
            nxt=same=0
            for v in bits(f):
                nxt|=A[v]; same+=(A[v]&f).bit_count()
            row.append((f.bit_count(),same)); f=nxt&~seen; seen|=f
        rows.append(tuple(row))
    return rows
def extend(by,n):
    bins=defaultdict(list); out=[]
    def add(A):
        rows=signatures(A); k=tuple(sorted(rows)); b=bins[k]; g=asgraph(A)
        nx.set_node_attributes(g,dict(enumerate(rows)),"sig")
        if not any(nx.is_isomorphic(g,h,node_match=lambda a,b:a["sig"]==b["sig"]) for h in b):
            out.append(tuple(A)); b.append(g)
    for A in by[n-2]:
        for es in it.combinations(edges(A),2):
            B=sub(A,es);flip(B,n-2,n-1);add(B)
        for v,row in enumerate(A):
            a,b,c=bits(row);x,y=n-2,n-1;B=list(A)+[0,0]
            for u,w in [(v,b),(v,c),(v,x),(x,y),(y,v),(x,b),(y,c)]:flip(B,u,w)
            add(B)
    for A in by.get(n-4,[]):
        w,x,y,z=range(n-4,n)
        for a,b in edges(A):
            B=list(A)+[0]*4
            for i,j in [(a,b),(a,w),(w,x),(w,y),(x,y),(x,z),(y,z),(z,b)]:flip(B,i,j)
            add(B)
    for i in range(4,(n-2)//2+1,2):
        for A in by[i]:
            for B in by[n-2-i]:
                for e in edges(A):
                    L=sub(A,(e,)); off=len(L)
                    for f in edges(B):
                        J=L+[v<<off for v in sub(B,(f,))];flip(J,i,n-1);add(J)
    return out

leafC=('KJ?kcS?QK@?d',((4,7),),())
child={1:('ENqg',((0,3),),()),2:leafC,3:('KIOgcUC_`_?F',((0,9),(1,2)),(leafC,))}
def rebuild(tree):
    s,es,kids=tree; A=asrows(nx.from_graph6_bytes(s.encode()))
    g=asgraph(sub(A,es)); r=len(A)
    for i,kid in enumerate(kids,1):
        h,t=rebuild(kid); off=len(g); g=nx.disjoint_union(g,h); g.add_edge(r+i,off+t)
    return g,r
def cnf(g):
    ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3)); cs=[]
    for v,row in ds.items():
        vs=[4*v+c+1 for c in range(4)]; cs.append(vs)
        cs.extend([-a,-b] for a,b in it.combinations(vs,2))
        for w,d in row.items():
            if w>v:cs.extend([-vs[c],-(4*w+c+1)] for c,s in enumerate(S) if d<=s)
    return cs,ds
def direct(tree):
    g,r=rebuild(tree); cs,ds=cnf(g); m=0
    for i,p in enumerate(P):
        ext=[]
        for c,(v,s) in enumerate(zip(p,S)):
            ext.extend([-(4*w+c+1)] for w,d in ds[r].items() if d<v)
            if v<s: ext.append([4*w+c+1 for w,d in ds[r].items() if d==v])
        with Glucose3(bootstrap_with=cs+ext) as q:
            if q.solve():m|=1<<i
    return m
assert [K(direct(child[k])) for k in (1,2,3)]==[32767,102399,94142]
by={4:[(14,13,11,7)]}; census={4:1,6:2,8:5,10:19,12:85,14:509,16:4060}; candidates=[]
with tempfile.TemporaryDirectory() as td:
    d=Path(td);(d/'e.cpp').write_text(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++11","-shared","-fPIC",str(d/'e.cpp'),"-o",str(d/'e.so')],check=True)
    lib=ct.CDLL(str(d/'e.so')); I=ct.c_int; L=ct.c_longlong
    lib.run.argtypes=[I,I,ct.POINTER(I),I,ct.POINTER(L),ct.POINTER(I)]
    lib.run.restype=I
    total=Counter()
    for n in range(4,17,2):
        if n>4: by[n]=extend(by,n)
        assert len(by[n])==census[n]
        print("Generated",n,len(by[n]),"elapsed",round(time.monotonic()-start,1),flush=True)
        stats=(L*7)(); done=0; m=3*n//2
        for A in by[n]:
            es=edges(A); flat=(I*(2*m))(*(v for e in es for v in e)); bad=(I*(2+m))()
            hit=lib.run(n,m,flat,int(n<=12),stats,bad)
            if hit:
                mark,r=bad[0],bad[1]; others=[e for e in bits(mark) if e!=r]
                rec=(nx.to_graph6_bytes(asgraph(A),header=False).strip().decode(),
                     (es[r],)+tuple(es[e] for e in others),tuple(child[bad[e+2]] for e in others))
                mo=direct(rec); assert not good(mo)
                print("Verified new type",mo,"acceptance",K(mo),"order",len(rebuild(rec)[0]),"recipe",rec,flush=True)
                candidates.append((mo,rec));break
            done+=1
            if n==16 and done%1000==0:
                print("Order 16 progress",done,"elapsed",round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>267:break
        print("Order",n,"completed cores",done,"marked subsets",stats[0],"rooted placements",stats[1],
              "exact decision queries",stats[2],"placements needing actual child classes",stats[3],
              "frontier witness counts",list(stats[4:]),"elapsed",round(time.monotonic()-start,1),flush=True)
        if done!=len(by[n]):break
        expected=m*(1<<(m-1)) if n<=12 else 2*math.comb(m,2)+3*math.comb(m,3)
        assert stats[1]==done*expected
        total["rooted placements"]+=stats[1]
        total["cores"]+=done
        total["forced to branch"]+=stats[3]
    print("Completed order totals:",dict(total),flush=True)
if candidates:
    pool=candidates+[(direct(t),t) for t in child.values()]
    for (m,t),(j,u) in it.combinations_with_replacement(pool,2):
        if K(m)&j:continue
        h,r=rebuild(t); f,v=rebuild(u); G=nx.disjoint_union(h,f); G.add_edge(r,len(h)+v)
        cs,_=cnf(G)
        with Glucose3(bootstrap_with=cs,with_proof=True) as q:
            assert not q.solve()
            print("Joined UNSAT",nx.to_graph6_bytes(G,header=False).strip().decode(),
                  "clauses",len(cs),"proof lines",len(q.get_proof()),flush=True)
        break
else:
    print("No outside type or incompatible pair.",flush=True)
```
