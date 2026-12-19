```python
# Rebuild in this run: only printed data, not checkpoint paths, survive a turn.
import base64
import ctypes as C
import itertools as it
import json
import shutil
import subprocess
import tempfile
import zlib
from collections import Counter
from functools import cache
from pathlib import Path

import networkx as nx

source = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
using G=array<U,24>;
using Col=array<int,24>;
using Sink=void(*)(const U*);
int ix(U x){return __builtin_ctz(x);}
int pop(U x){return __builtin_popcount(x);}

string canon(const G& g,int n,Col c,int m){
    array<unsigned,24> sig;
    for(;;){
        for(int v=0;v<n;v++){
            array<int,3> t{};int j=0;
            for(U q=g[v];q;q&=q-1)t[j++]=c[ix(q)]+1;
            sort(t.begin(),t.end());
            sig[v]=((((c[v]*32+t[0])*32+t[1])*32+t[2])*32+v);
        }
        sort(sig.begin(),sig.begin()+n);
        int h=0;
        for(int i=0;i<n;i++){
            if(i && (sig[i]>>5)!=(sig[i-1]>>5))++h;
            c[sig[i]&31]=h;
        }
        if(m==h+1)break;
        m=h+1;
    }
    if(m==n){
        string out(3*n,0);
        for(int v=0;v<n;v++){
            int j=3*c[v];
            for(U q=g[v];q;q&=q-1)out[j++]=1+c[ix(q)];
            sort(out.begin()+3*c[v],out.begin()+j);
        }
        return out;
    }
    Col cnt{}; for(int i=0;i<n;i++)cnt[c[i]]++;
    int cell=-1;
    for(int j=0;j<m;j++)if(cnt[j]>1 && (cell<0||cnt[j]<cnt[cell]))cell=j;
    string best;
    for(int i=0;i<n;i++)if(c[i]==cell){
        bool twin=false;
        for(int j=0;j<i;j++)if(c[j]==cell && !((g[j]^g[i])&~((1u<<i)|(1u<<j))))twin=true;
        if(twin)continue;
        Col b=c;b[i]=m;
        string z=canon(g,n,b,m+1);
        if(best.empty()||z<best)best=z;
    }
    return best;
}
struct Job{
    int n,k;Sink sink;unordered_set<string> seen;
    void emit(const G& g){
        if(seen.insert(canon(g,n,Col{},1)).second)sink(g.data());
    }
};
struct Ext{
    Job& J;int d,r,ar;U full;G g{};U cap1=0,cap2=0,cap3=0;
    vector<U> choices;array<U,8> un{};array<U,3> chosen{};
    unordered_map<U,int> mem;
    Ext(Job& j,int d_,int a,const U* p):J(j),d(d_),r(j.n-1-d_),ar(a),full((1u<<r)-1){
        copy(p,p+r,g.begin());
        for(int i=0;i<r;i++){
            int c=3-pop(g[i]);U b=1u<<i;
            if(c>=1)cap1|=b;
            if(c>=2)cap2|=b;
            if(c>=3)cap3|=b;
        }
    }
    int alpha(U p){
        if(!p)return 0;
        auto it=mem.find(p);if(it!=mem.end())return it->second;
        int v=-1,hi=-1;bool forced=false;
        for(U q=p;q;q&=q-1){
            int u=ix(q),h=pop(g[u]&p);
            if(h<=1){forced=true;v=u;break;}
            if(h>hi){v=u;hi=h;}
        }
        U z=p&~(1u<<v);int a=1+alpha(z&~g[v]);
        if(!forced)a=max(a,alpha(z));
        mem.emplace(p,a);return a;
    }
    void step(int t,int first,U once,U twice,U thrice,int best){
        if(t==d){
            if(best!=J.k)return;
            for(int i=0;i<r;i++)
                if(pop(g[i])+int(once>>i&1)+int(twice>>i&1)+int(thrice>>i&1)<d)return;
            U reached=once,front=once;
            while(front){
                U qn=0;
                for(U q=front;q;q&=q-1)qn|=g[ix(q)];
                front=qn&~reached;reached|=front;
            }
            if(reached!=full)return;
            G out=g;int x=r+d;
            for(int i=0;i<d;i++){
                int y=r+i;
                out[x]|=1u<<y;out[y]=(1u<<x)|chosen[i];
                for(U q=chosen[i];q;q&=q-1)out[ix(q)]|=1u<<y;
            }
            J.emit(out);return;
        }
        U bad=(once&~cap2)|(twice&~cap3)|thrice;
        int h=1<<t;
        for(int j=first;j<(int)choices.size();j++){
            U z=choices[j];if(z&bad)continue;
            int b=best;
            for(int s=0;s<h;s++){
                U u=un[s]|z;un[h+s]=u;
                int a=1+pop(s);
                if(a+ar>b)b=max(b,a+alpha(full&~u));
                if(b>J.k)break;
            }
            if(b<=J.k){
                chosen[t]=z;step(t+1,j,once|z,twice|(once&z),thrice|(twice&z),b);
            }
        }
    }
    void run(){
        int need=0;
        for(int i=0;i<r;i++)need+=max(0,d-pop(g[i]));
        if(need>2*d || (d==3 && need!=2*d))return;
        if(d==1)choices.push_back(0);
        for(U q=cap1;q;q&=q-1){
            U b=q&-q;
            if(d<=2)choices.push_back(b);
            for(U p=(q^b)&~g[ix(b)];p;p&=p-1)choices.push_back(b|(p&-p));
        }
        step(0,0,0,0,0,1+ar);
    }
};
struct Expand{
    int n,m;const int* e;long long* hist;Sink sink;int count[36]={};
    static int alpha(const G& g,U p){
        if(!p)return 0;
        int v=-1,hi=-1;
        for(U q=p;q;q&=q-1){
            int u=ix(q),d=pop(g[u]&p);
            if(d<=1)return 1+alpha(g,p&~(g[u]|(1u<<u)));
            if(d>hi){v=u;hi=d;}
        }
        p&=~(1u<<v);
        return max(alpha(g,p),1+alpha(g,p&~g[v]));
    }
    void visit(int left,int first){
        if(left){
            for(int i=first;i<m;i++){count[i]++;visit(left-1,i);count[i]--;}
            return;
        }
        G g{};int next=n;
        auto edge=[&](int a,int b){
            if(a==b || (g[a]&(1u<<b)) || (g[a]&g[b]))return false;
            g[a]|=1u<<b;g[b]|=1u<<a;return true;
        };
        for(int i=0;i<m;i++){
            int a=e[2*i];
            for(int k=0;k<count[i];k++){
                if(!edge(a,next))return;
                a=next++;
            }
            if(!edge(a,e[2*i+1]))return;
        }
        int k=alpha(g,(1u<<24)-1);hist[k]++;
        if(k==9)sink(g.data());
    }
};
extern "C" {
void* newjob(int n,int k,Sink s){return new Job{n,k,s,{}};}
void drop(void* j){delete (Job*)j;}
void ext(void* j,int d,int ar,const U* p){Ext(*(Job*)j,d,ar,p).run();}
void expand(int n,const int* e,long long* h,Sink s){Expand{n,3*n/2,e,h,s}.visit(24-n,0);}
}
'''
tmp = tempfile.TemporaryDirectory()
root = Path(tmp.name)
(root/"host.cpp").write_text(source)
subprocess.run([shutil.which("c++") or "g++", "-std=c++17", "-O3", "-shared", "-fPIC",
                str(root/"host.cpp"), "-o", str(root/"host.so")], check=True)
lib = C.CDLL(str(root/"host.so"))
U = C.c_uint32
sink = C.CFUNCTYPE(None, C.POINTER(U))
lib.newjob.argtypes = [C.c_int,C.c_int,sink]
lib.newjob.restype = C.c_void_p
lib.drop.argtypes = [C.c_void_p]
lib.drop.restype = None
lib.ext.argtypes = [C.c_void_p,C.c_int,C.c_int,C.POINTER(U)]
lib.ext.restype = None
lib.expand.argtypes = [C.c_int,C.POINTER(C.c_int),C.POINTER(C.c_longlong),sink]
lib.expand.restype = None

def graph(a):
    g=nx.Graph()
    g.add_nodes_from(range(len(a)))
    g.add_edges_from((u,v) for v,b in enumerate(a) for u in range(v) if b>>u&1)
    return g

def planar(a):
    # Suppression, with parallel edges merged, preserves planarity.
    g=list(a)
    for _ in range(len(g)):
        v=next((v for v,b in enumerate(g) if b and b.bit_count()<=2),None)
        if v is None:break
        q=g[v];g[v]=0
        while q:
            b=q&-q;q^=b
            u=b.bit_length()-1
            g[u]&=~(1<<v)
            if q:
                w=q.bit_length()-1
                g[u]|=q;g[w]|=b
    return not any(g) or nx.check_planarity(graph(g))[0]

def lb(n):
    return (3*n+7)//8

@cache
def parts(n,k,m,lo):
    if n==0:return ((),)
    if m==0 or lb(n)>k:return ()
    return tuple(((s,a),)+tail
                 for s in range(lo[0],n+1)
                 for a in range(lb(s),min(s,k-lb(n-s))+1) if (s,a)>=lo
                 for tail in parts(n-s,k-a,m-1,(s,a)))

@cache
def db(n,k,cubic):
    if n==1:return ((0,),) if not cubic and k==1 else ()
    if k<lb(n) or k>=n or (cubic and n%2):return ()
    rows=[]; errors=[]
    @sink
    def accept(p):
        try:
            a=tuple(p[i] for i in range(n))
            if planar(a):rows.append(a)
        except Exception as exc:
            errors.append(exc)
    j=lib.newjob(n,k,accept)
    try:
        for d in ((3,) if cubic else (1,2)):
            r=n-d-1
            if r<0:continue
            for partition in parts(r,k-1,2*d,(1,1)):
                pools=[]
                for key,grp in it.groupby(partition):
                    src=db(*key,False)
                    if not src:break
                    pools.append(it.combinations_with_replacement(src,sum(1 for _ in grp)))
                else:
                    ar=sum(x[1] for x in partition)
                    for blocks in it.product(*pools):
                        g=[]
                        for block in blocks:
                            for comp in block:
                                off=len(g);g.extend(b<<off for b in comp)
                        lib.ext(j,d,ar,(U*max(1,r))(*g))
                        if errors:raise errors[0]
    finally:
        lib.drop(j)
    return tuple(rows)

def g6(g):
    return nx.to_graph6_bytes(g,header=False).decode().strip()

hosts={}
for n in (8,16,24):
    hosts[n]=[graph(a) for c in (False,True) for a in db(n,3*n//8,c)]
    print("connected tight",n,len(hosts[n]),
          dict(sorted(Counter(sum(d==2 for _,d in g.degree()) for g in hosts[n]).items())),
          flush=True)
assert [len(hosts[n]) for n in (8,16,24)]==[1,6,16]
wire=json.dumps([[g6(g) for g in hosts[n]] for n in (8,16,24)]).encode()
print("portable graph6 census (base64/zlib/JSON):",
      base64.b64encode(zlib.compress(wire,9)).decode(),flush=True)

def suppress(G):
    K=nx.MultiGraph(G)
    for v in sorted(u for u,d in G.degree() if d==2):
        u,w=[y for _,y,_ in K.edges(v,keys=True)]
        K.remove_node(v);K.add_edge(u,w)
    assert all(d==3 for _,d in K.degree())
    return nx.convert_node_labels_to_integers(K,ordering="sorted")

ht=hosts[24]
kernels=[]
target={j for j,g in enumerate(ht) if sum(d==2 for _,d in g.degree()) in (0,2,4)}
for j in sorted(target):
    K=suppress(ht[j])
    if not any(nx.is_isomorphic(K,H) for H in kernels):kernels.append(K)
covered=set()
for K in kernels:
    E=list(K.edges());flat=[x for e in E for x in e]
    hist=(C.c_longlong*25)();hits=[]
    @sink
    def save(p):
        hits.append(tuple(p[i] for i in range(24)))
    lib.expand(len(K),(C.c_int*len(flat))(*flat),hist,save)
    matched=set()
    for a in hits:
        G=graph(a)
        ids=[j for j in target if G.number_of_edges()==ht[j].number_of_edges()
             and nx.is_isomorphic(G,ht[j])]
        assert len(ids)==1
        matched.update(ids)
    covered.update(matched)
    print("kernel order/loops/parallel excess",len(K),nx.number_of_selfloops(K),
          len(E)-len({tuple(sorted(e)) for e in E}),
          "labeled simple triangle-free placements by alpha",
          {k:h for k,h in enumerate(hist) if h},"tight classes",len(matched),flush=True)
assert covered==target
print("subdivision cross-check covered all",len(target),"missing connected hosts",flush=True)
tmp.cleanup()

from pysat.solvers import Solver

def cover8(G):
    n=len(G)
    def x(v,c):return 8*v+c+1
    clauses=[]
    for v in G:
        row=[x(v,c) for c in range(8)]
        clauses.extend([-z for z in t] for t in it.combinations(row,4))
        clauses.extend(list(t) for t in it.combinations(row,6))
    for u,v in G.edges():
        clauses.extend([[-x(u,c),-x(v,c)] for c in range(8)])
    u,v=next(iter(G.edges()))
    clauses.extend([[x(u,c)] for c in range(3)])
    clauses.extend([[x(v,c)] for c in range(3,6)])
    with Solver(name="g3",bootstrap_with=clauses) as so:
        if not so.solve():return None
        pos=set(so.get_model())
    sets=[sum(1<<v for v in G if x(v,c) in pos) for c in range(8)]
    assert all(s.bit_count()==3*n//8 and
               not any((s>>u & s>>v)&1 for u,v in G.edges()) for s in sets)
    assert all(sum(s>>v&1 for s in sets)==3 for v in G)
    return sets

def stats(G):
    N=[sum(1<<u for u in G[v]) for v in range(len(G))]
    @cache
    def best(p):
        if not p:return 0,1
        b=p&-p;q=p^b
        i,c=best(q);j,d=best(q&~N[b.bit_length()-1]);j+=1
        return (i,c) if i>j else (j,d) if i<j else (i,c+d)
    full=(1<<len(G))-1
    k,h=best(full)
    assert k==9
    f=[d if j==8 else 0 for v in G for j,d in [best(full&~(N[v]|(1<<v)))]]
    assert sum(f)==9*h
    return h,min(f),max(f)

B,=hosts[8]
family=[("connected",G) for G in ht]
family.extend(("16+8",nx.disjoint_union(H,B)) for H in hosts[16])
family.append(("8+8+8",nx.disjoint_union_all([B,B,B])))
summary=Counter()
for kind,G in family:
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    h,lo,hi=stats(G)
    cover=cover8(G)
    summary[kind,cover is not None,lo==hi]+=1
    if all(d==3 for _,d in G.degree()) or cover is None:
        print(kind,"graph6",repr(g6(G)),"nine-sets/min/max occurrences",(h,lo,hi),
              "eight-set certificate",None if cover is None else [f"{s:06x}" for s in cover],
              flush=True)
print("(component type, admits eight-set cover, uniform on all nine-sets works):",dict(summary))
```
