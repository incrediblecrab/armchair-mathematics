```python
import ctypes as ct
import itertools as it
import math, shutil, subprocess, tempfile, time
from collections import Counter
from pathlib import Path
import networkx as nx
from pysat.solvers import Minisat22, Glucose3

# Test the same bridge obstruction on larger cores: every connected
# noncyclic three-sheeted Petersen cover, including all choices of ports.
start=time.monotonic()
S=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
def accept(m):
    return sum(1<<j for j,q in enumerate(P)
               if any(m>>i&1 and all(a+1+b>s for a,b,s in zip(p,q,S)) for i,p in enumerate(P)))
def cert(m):
    def has(c,mc,md):
        return any(m>>i&1 and p[c]==0 and p[2]>=mc and p[3]>=md for i,p in enumerate(P))
    return has(0,1,3) or has(0,2,2) or (has(0,2,1) and has(2,0,3))
def edges(g):return sorted(tuple(sorted(e)) for e in g.edges())
def sub(g,es):
    h=g.copy()
    for r,(u,v) in enumerate(es,len(g)):
        h.remove_edge(u,v);h.add_edges_from(((u,r),(v,r)))
    return h
def form(g):
    cs=[];ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3))
    for v,row in ds.items():
        vs=[4*v+c+1 for c in range(4)]
        cs.append(vs);cs.extend([-a,-b] for a,b in it.combinations(vs,2))
        for w,d in row.items():
            if w>v:cs.extend([-vs[c],-(4*w+c+1)] for c,s in enumerate(S) if d<=s)
    return cs,ds
def mask(g,r):
    cs,ds=form(g);hi=4*len(g);tests=[]
    for c,s in enumerate(S):
        for t in range(1,s+1):
            if t==1:z=-(4*r+c+1)
            else:
                hi+=1;z=hi;xs=[4*v+c+1 for v,d in ds[r].items() if d<t]
                cs.extend([-z,-x] for x in xs);cs.append([z]+xs)
            tests.append((c,t,z))
    with Minisat22(bootstrap_with=cs) as q:
        return sum(1<<i for i,p in enumerate(P) if q.solve(
            assumptions=[z if p[c]>=t else -z for c,t,z in tests]))
def direct(g,r):
    base,ds=form(g);m=0
    for i,p in enumerate(P):
        ext=[]
        for c,(v,s) in enumerate(zip(p,S)):
            ext.extend([-(4*w+c+1)] for w,d in ds[r].items() if d<v)
            if v<s:ext.append([4*w+c+1 for w,d in ds[r].items() if d==v])
        with Glucose3(bootstrap_with=base+ext) as q:
            if q.solve():m|=1<<i
    return m

# Gauge-fix on the outer path 0-1-2-3-4 and all five spokes. Edge
# permutations map sheets at the smaller endpoint to the larger endpoint.
G=nx.petersen_graph();E=edges(G)
tree=[(i,i+1) for i in range(4)]+[(i,i+5) for i in range(5)]
chords=[e for e in E if e not in tree];assert len(chords)==6
perm=list(it.permutations(range(3)));ix={p:i for i,p in enumerate(perm)}
mul=[[ix[tuple(p[q[j]] for j in range(3))] for q in perm] for p in perm]
inv=[row.index(0) for row in mul]
conj=[[mul[a][mul[x][inv[a]]] for x in range(6)] for a in range(6)]
odd={i for i,p in enumerate(perm) if sum(p[a]>p[b] for a,b in it.combinations(range(3),2))%2}
def canon(code): return min(tuple(row[x] for x in code) for row in conj)
codes={canon(c) for c in it.product(range(6),repeat=6) if set(c)&odd and len(set(c)-{0})>=2}
assert len(codes)==7623
def voltage(c):
    d=dict.fromkeys(tree,0);d.update(zip(chords,c))
    d.update({(v,u):inv[x] for (u,v),x in list(d.items())})
    return d
autos=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
def orbit(c):
    V=voltage(c);o=set()
    for f in autos:
        h=[0]*10
        for u,v in tree:h[v]=mul[V[f[u],f[v]]][h[u]]
        out=tuple(mul[inv[h[v]]][mul[V[f[u],f[v]]][h[u]]] for u,v in chords)
        o.add(canon(out))
    return o
def cover(c):
    h=nx.Graph();h.add_nodes_from(range(30));v=voltage(c)
    for u,w in E:
        for i,j in enumerate(perm[v[u,w]]):h.add_edge(3*u+i,3*w+j)
    return h
unseen=set(codes);orbits=[]
while unseen:
    c=min(unseen);o=orbit(c)
    assert c in o and o<=unseen
    unseen-=o;orbits.append((c,len(o)))
print("Pre-base-automorphism classes",len(codes),"projection-respecting orbits",len(orbits),
      "orbit-size histogram",dict(Counter(w for c,w in orbits)),flush=True)

def leaf(s,e):
    g=nx.from_graph6_bytes(s.encode());return sub(g,(e,)),len(g)
lc=leaf('KJ?kcS?QK@?d',(4,7))
f=sub(nx.from_graph6_bytes(b'KIOgcUC_`_?F'),((0,9),(1,2)))
off=len(f);f=nx.disjoint_union(f,lc[0]);f.add_edge(13,off+lc[1])
kids=[leaf('ENqg',(0,3)),lc,(f,12)]
km=[direct(h,r) for h,r in kids]
assert list(map(accept,km))==[32767,102399,94142]
freq=Counter();examples={};cgraphs=[]
for c,w in orbits:
    g=cover(c)
    assert nx.is_connected(g) and set(dict(g.degree()).values())=={3}
    cgraphs.append(g)
    for e in edges(g):
        h=sub(g,(e,));m=mask(h,30);freq[m]+=w
        if m not in examples:examples[m]=(c,e)
assert sum(freq.values())==45*7623
for m,(c,e) in examples.items():assert direct(sub(cover(c),(e,)),30)==m
print("Single-edge placements:",45*len(orbits),"weighted",sum(freq.values()),
      "exact masks and weighted frequencies",dict(sorted(freq.items())),
      "outside invariant",sorted(m for m in freq if not cert(m)),flush=True)
print("Leaf acceptance frequencies",dict(sorted(Counter({
    a:sum(v for m,v in freq.items() if accept(m)==a) for a in set(map(accept,freq))}).items())),flush=True)

# Exact frontier preservation for two and three distinct subdivision sites.
# Child acceptance 1: the site's colour is not D; 2: not C;
# 3: its closed neighbourhood cannot contain both C and D.
src=r'''
#include <cstdint>
#include <cstring>
using U=uint64_t;
struct T{
 int uv[45][2],marks[3],k,N,r,others[2],kind[2],failed=-1;
 U base[33]{},a[33],r2[33],r3[33],cross[33],all,bc,bd;
 long long stats[5]{};
 static int ix(U x){return __builtin_ctzll(x);}
 bool sat(U u,U A,U B,U C,U D){
   if(!u)return true;
   if(u&~(A|B|C|D))return false;
   U l=A|B,h=C|D,ab=A&B,cd=C&D;
   U t=u&~(ab|cd|(l&h));
   if(!t)t=u&~((ab&h)|(cd&l));
   if(!t)t=u&~(ab&cd);
   if(!t)t=u;
   U b=t&-t,w=u^b;int v=ix(b);
   return ((b&A)&&sat(w,A&~a[v],B,C,D))||((b&B)&&sat(w,A,B&~a[v],C,D))||
          ((b&C)&&sat(w,A,B,C&~r2[v],D&~cross[v]))||((b&D)&&sat(w,A,B,C&~cross[v],D&~r3[v]));
 }
 bool pin(int c,int mc,int md){
   U b=1ull<<r,ball[]={0,b,b|a[r],b|r2[r]};
   U A=all,C=all&~(bc|ball[mc]),D=all&~(bd|ball[md]);
   if(c==0)A&=~a[r];
   else{if(!(b&C))return false;C&=~r2[r];D&=~cross[r];}
   return sat(all^b,A,all,C,D);
 }
 bool certify(int depth){
   stats[2]++;bc=bd=0;std::memset(cross,0,N*sizeof(U));
   for(int i=0;i<k-1;i++){
     int v=others[i],t=kind[i];U b=1ull<<v;
     if(!t||t==1)bd|=b;
     if(!t||t==2)bc|=b;
     if(!t||t==3){U s=b|a[v];for(U x=s;x;x&=x-1)cross[ix(x)]|=s;}
   }
   if(pin(0,1,3)||pin(0,2,2)||(pin(0,2,1)&&pin(2,0,3)))return true;
   if(!depth)stats[3]++;
   if(depth==k-1)return false;
   for(int t=1;t<=3;t++){kind[depth]=t;if(!certify(depth+1))return false;}
   kind[depth]=0;return true;
 }
 bool check(){
   N=30+k;std::memcpy(a,base,sizeof(a));
   for(int i=0;i<k;i++){
     int u=uv[marks[i]][0],v=uv[marks[i]][1],p=30+i;
     a[u]^=(1ull<<v)|(1ull<<p);a[v]^=(1ull<<u)|(1ull<<p);a[p]=(1ull<<v)|(1ull<<u);
   }
   all=(1ull<<N)-1;
   for(int i=0;i<N;i++){U s=a[i];for(U t=a[i];t;t&=t-1)s|=a[ix(t)];r2[i]=s;}
   for(int i=0;i<N;i++){U s=r2[i];for(U t=a[i];t;t&=t-1)s|=r2[ix(t)];r3[i]=s;}
   for(int j=0;j<k;j++){
     r=30+j;int t=0;for(int i=0;i<k;i++)if(i!=j)others[t++]=30+i;
     kind[0]=kind[1]=0;stats[k-2]++;
     if(!certify(0)){failed=j;return false;}
   }
   return true;
 }
};
extern "C" int run(int *uv,long long *stats,int *bad){
 T t{}; std::memcpy(t.uv,uv,sizeof(t.uv));
 for(int i=0;i<45;i++){int u=uv[2*i],v=uv[2*i+1];t.base[u]|=1ull<<v;t.base[v]|=1ull<<u;}
 for(int i=0;i<45&&t.failed<0;i++)for(int j=i+1;j<45&&t.failed<0;j++){
   t.marks[0]=i;t.marks[1]=j;t.k=2;if(!t.check())break;
   t.k=3;for(int z=j+1;z<45;z++){t.marks[2]=z;if(!t.check())break;}
 }
 std::memcpy(stats,t.stats,5*sizeof(long long));
 if(t.failed<0)return 0;
 bad[0]=t.k;bad[1]=t.failed;for(int i=0;i<t.k;i++)bad[2+i]=t.marks[i];
 for(int i=0;i<t.k-1;i++)bad[5+i]=t.kind[i];return 1;
}
'''
outside=[]
with tempfile.TemporaryDirectory() as td:
    d=Path(td);(d/'e.cpp').write_text(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++11","-shared","-fPIC",str(d/'e.cpp'),"-o",str(d/'e.so')],check=True)
    lib=ct.CDLL(str(d/'e.so'));I=ct.c_int;L=ct.c_longlong;IP=ct.POINTER(I)
    lib.run.argtypes=[IP,ct.POINTER(L),IP];lib.run.restype=I
    tally=[0]*4;weighted=[0]*2
    for index,(g,(c,w)) in enumerate(zip(cgraphs,orbits),1):
        es=edges(g);flat=(I*90)(*(v for e in es for v in e));st=(L*5)();bad=(I*7)()
        hit=lib.run(flat,st,bad)
        for i in range(4):tally[i]+=st[i]
        for i in range(2):weighted[i]+=st[i]*w
        if hit:
            k,j=bad[0],bad[1];marks=[es[z] for z in bad[2:2+k]]
            h=sub(g,marks);r=30+j
            for i,t in zip((i for i in range(k) if i!=j),bad[5:5+k-1]):
                f,z=kids[t-1];off=len(h);h=nx.disjoint_union(h,f);h.add_edge(30+i,off+z)
            m=direct(h,r);assert not cert(m)
            outside.append((m,h,r))
            print("New verified type",m,"voltage",c,"marks",marks,"root index",j,
                  "child types",list(bad[5:5+k-1]),"order",len(h),flush=True)
            break
        if time.monotonic()-start>260:break
    print("Transfer orbits completed",index-int(bool(outside)),"of",len(orbits),
          "arity-2/3 placements, queries, branches",tally,"weighted placements",weighted,flush=True)
    if index==len(orbits) and not outside:
        assert weighted==[7623*k*math.comb(45,k) for k in (2,3)]
pool=[(m,*kids[i]) for i,m in enumerate(km)]+outside
pool.extend((m,sub(cover(c),(e,)),30) for m,(c,e) in examples.items())
for (m,h,r),(n,f,z) in it.combinations_with_replacement(pool,2):
    if not accept(m)&n:
        J=nx.disjoint_union(h,f);J.add_edge(r,len(h)+z);cs,_=form(J)
        assert not direct(J,r)
        with Glucose3(bootstrap_with=cs,with_proof=True) as q:
            assert not q.solve()
            print("Verified incompatible join, graph6",nx.to_graph6_bytes(J,header=False).strip().decode(),
                  "CNF clauses",len(cs),"proof lines",len(q.get_proof()),flush=True)
        break
else: print("No incompatible bridge pair.",flush=True)
print("Elapsed",round(time.monotonic()-start,1))
```
