```python
import ctypes as C
import itertools
import os
import subprocess
import tempfile
import time
from collections import Counter, defaultdict

import networkx as nx
import numpy as np

# Try to settle the entire one-flip layer for *all* weights, not just
# single-vertex perturbations. A verified C11 map gives an (11:5)-coloring.
start = time.monotonic()
tmp = tempfile.TemporaryDirectory(prefix="flipcolor_")
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstring>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using P=array<int,3>;
struct Path{int u,v,d;vector<int> walk;};
struct Core{
    vector<Path> paths;
    vector<vector<pair<int,int>>> adj;
    int b=0;
    Core(int n,int m,const int *e){
        vector<vector<pair<int,int>>> a(n);vector<char> used(m);
        for(int i=0;i<m;i++){
            int u=e[2*i],v=e[2*i+1];
            a[u].push_back({v,i});a[v].push_back({u,i});
        }
        vector<int> id(n,-1);
        for(int v=0;v<n;v++)if(a[v].size()!=2)id[v]=b++;
        adj.resize(b);
        for(int s=0;s<n;s++)if(id[s]>=0)for(auto [v,i]:a[s]){
            if(used[i])continue;
            vector<int> w={s,v};used[i]=1;
            while(id[v]<0){
                auto [t,j]=a[v][0].second==i?a[v][1]:a[v][0];
                assert(!used[j]);used[j]=1;i=j;v=t;w.push_back(v);
            }
            int u=id[s],z=id[v],d=w.size()-1;
            paths.push_back({u,z,d,move(w)});
            adj[u].push_back({z,d});adj[z].push_back({u,d});
        }
        assert(b&&count(used.begin(),used.end(),0)==0);
    }
    string canon(vector<int> c){
        int k=*max_element(c.begin(),c.end())+1;
        for(;;){
            vector<vector<int>> sig(b);vector<int> ix(b);
            for(int v=0;v<b;v++){
                ix[v]=v;
                for(auto [u,d]:adj[v])sig[v].push_back(256*d+c[u]);
                sort(sig[v].begin(),sig[v].end());sig[v].insert(sig[v].begin(),c[v]);
            }
            sort(ix.begin(),ix.end(),[&](int u,int v){return sig[u]<sig[v];});
            int s=0;
            for(int i=0;i<b;i++){
                if(i&&sig[ix[i]]!=sig[ix[i-1]])s++;
                c[ix[i]]=s;
            }
            if(s+1==k)break;
            k=s+1;
        }
        if(k==b){
            vector<P> code;
            for(auto &p:paths)code.push_back({min(c[p.u],c[p.v]),max(c[p.u],c[p.v]),p.d});
            sort(code.begin(),code.end());string s;s+=char(b);
            for(auto p:code)for(int x:p)s+=char(x);
            return s;
        }
        vector<int> cnt(k);for(int x:c)cnt[x]++;
        int j=-1;for(int i=0;i<k;i++)if(cnt[i]>1&&(j<0||cnt[i]<cnt[j]))j=i;
        string best;
        for(int v=0;v<b;v++)if(c[v]==j){
            auto cc=c;cc[v]=k;auto z=canon(move(cc));
            if(best.empty()||z<best)best=move(z);
        }
        return best;
    }
};
extern "C" int code(int n,int m,const int* e,char *out){
    Core g(n,m,e);string z=g.canon(vector<int>(g.b));memcpy(out,z.data(),z.size());return z.size();
}
constexpr int ALL=2047;
int reach[11][2048];bool init=false;
void initreach(){
    if(init)return;
    for(int s=0;s<=ALL;s++)reach[0][s]=s;
    for(int d=1;d<=10;d++)for(int s=0;s<=ALL;s++){
        int x=reach[d-1][s];
        reach[d][s]=((x<<1)|(x>>10)|(x>>1)|((x&1)<<10))&ALL;
    }
    for(int s=1;s<=ALL;s++)assert(reach[10][s]==ALL);
    init=true;
}
struct Solver{
    Core& g;int limit,nodes=0;vector<int> deg,ans;
    Solver(Core& graph,int lim):g(graph),limit(lim),deg(g.b){
        for(int i=0;i<g.b;i++)for(auto [v,d]:g.adj[i])deg[i]+=max(10-d,0);
    }
    int solve(vector<int> dom,vector<int> todo){
        if(++nodes>limit)return -1;
        vector<char> queued(g.b);
        for(int v:todo)queued[v]=1;
        while(!todo.empty()){
            int u=todo.back();todo.pop_back();queued[u]=0;
            for(auto [v,d]:g.adj[u]){
                if(d>=10)continue;
                int z=dom[v]&reach[d][dom[u]];
                if(!z)return 0;
                if(z!=dom[v]){
                    dom[v]=z;
                    if(!queued[v]){todo.push_back(v);queued[v]=1;}
                }
            }
        }
        int j=-1,best=100000;
        for(int i=0;i<g.b;i++){
            int s=__builtin_popcount((unsigned)dom[i]);
            if(s==1)continue;
            int k=1000*s-deg[i];
            if(k<best){j=i;best=k;}
        }
        if(j<0){
            for(auto &p:g.paths)if(!(reach[min(10,p.d)][dom[p.u]]&dom[p.v]))return 0;
            ans=dom;return 1;
        }
        for(int m=dom[j];m;m&=m-1){
            auto cc=dom;cc[j]=m&-m;int z=solve(move(cc),{j});
            if(z)return z;
        }
        return 0;
    }
    int run(int* out){
        initreach();
        vector<int> dom(g.b,ALL),q;
        int strong=-1,score=-1;
        for(int i=0;i<(int)g.paths.size();i++){
            auto &p=g.paths[i];
            if(p.d==1&&deg[p.u]+deg[p.v]>score){score=deg[p.u]+deg[p.v];strong=i;}
        }
        if(strong>=0){
            auto &p=g.paths[strong];dom[p.u]=1;dom[p.v]=2;q={p.u,p.v};
        }else{int v=max_element(deg.begin(),deg.end())-deg.begin();dom[v]=1;q={v};}
        int z=solve(move(dom),move(q));
        if(z!=1)return z;
        for(auto &p:g.paths){
            int h=__builtin_ctz((unsigned)ans[p.u]),end=ans[p.v];
            out[p.walk[0]]=h;
            for(int t=1;t<=p.d;t++){
                int a=(h+1)%11,b=(h+10)%11,r=min(10,p.d-t);
                h=(reach[r][1<<a]&end)?a:b;
                assert(reach[r][1<<h]&end);
                out[p.walk[t]]=h;
            }
        }
        return 1;
    }
};
extern "C" int color(int n,int m,const int* e,int limit,int* out,int* nodes){
    Core g(n,m,e);Solver s(g,limit);int z=s.run(out);*nodes=s.nodes;return z;
}
'''
src=os.path.join(tmp.name,"f.cpp")
so=os.path.join(tmp.name,"f.so")
with open(src,"w") as f:f.write(cpp)
subprocess.run(["g++","-O3","-shared","-fPIC","-std=c++17",src,"-o",so],check=True)
lib=C.CDLL(so)
P=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
lib.code.argtypes=[C.c_int,C.c_int,P,C.c_void_p]
lib.color.argtypes=[C.c_int,C.c_int,P,C.c_int,P,C.POINTER(C.c_int)]
buf=C.create_string_buffer(1024)
labels=np.empty(123,np.int32)
nodes=C.c_int()
def key(es):
    n=lib.code(123,len(es),es,buf)
    assert 0<n<1024
    return buf.raw[:n]
palette=np.array([sum(1<<((h+2*j)%11) for j in range(5)) for h in range(11)],np.int32)
def color(es,limit):
    labels.fill(-1)
    z=lib.color(123,len(es),es,limit,labels,C.byref(nodes))
    if z==1:
        assert labels.min()>=0 and labels.max()<11
        x,y=es.T
        assert np.isin((labels[x]-labels[y])%11,[1,10]).all()
        assert not np.bitwise_and(palette[labels[x]],palette[labels[y]]).any()
    return z,nodes.value
def edge(u,v):
    return (u,v) if u<v else (v,u)
def pairs(f):
    return zip(f,f[1:]+f[:1])
def edges(fs):
    return {edge(u,v) for f in fs for u,v in pairs(f)}
def ea(es):
    return np.ascontiguousarray(list(es),dtype=np.int32)
def makeH():
    fs=[]
    for s in range(2):
        a,b,c,d=[(s+j)%4 for j in range(4)]
        t=4+32*s;p,q,r,x,y,z=range(t,t+6)
        P=list(range(t+6,t+16));Q=list(range(t+16,t+26));T=list(range(t+26,t+32))
        fs.extend(([c,p]+P+[q],[x,p]+P+[q],[x,y]+Q+[z],[r,y]+Q+[z],
                   [a,b,c,p,x,z,r]+T[::-1],[a,d,c,q,x,y,r]+T[::-1]))
    return tuple(map(tuple,fs))
F=makeH()
def double(seed):
    a,b,t,h=seed
    M={F[b][(t+h*l)%13]:v for l,v in enumerate(F[a])}
    M.update({v:68+i for i,v in enumerate(sorted(set(range(68))-set(M)))})
    return tuple(f for i,f in enumerate(F) if i!=a)+tuple(
        tuple(M[v] for v in f) for i,f in enumerate(F) if i!=b)
def alpha(n,E):
    adj={i:set() for i in range(n)}
    for u,v in E:
        adj[u].add(v);adj[v].add(u)
    order=[]
    while adj:
        u=min(adj,key=lambda v:len(adj[v]))
        T=adj.pop(u);order.append(u)
        for v in T:
            adj[v].remove(u);adj[v].update(T-{v})
    r={v:i for i,v in enumerate(order)}
    B=[[] for _ in order];bad=np.array([[0,0],[0,-n-1]],np.int16)
    for u,v in E:
        i,j=sorted((r[u],r[v]));B[i].append(((i,j),bad))
    offset=0
    for i,ls in enumerate(B):
        S=sorted({i}|{v for scope,_ in ls for v in scope})
        arr=np.array([0,1],np.int16).reshape((2,)+(1,)*(len(S)-1))
        for scope,f in ls:arr=arr+f.reshape(tuple(2 if v in scope else 1 for v in S))
        m=arr.max(axis=0)
        if len(S)>1:B[S[1]].append((tuple(S[1:]),m))
        else:offset+=int(m)
    return offset
def norm(f):
    i=f.index(min(f))
    return min(tuple(f[(i+h*j)%len(f)] for j in range(len(f))) for h in (1,-1))
def seedit():
    G=nx.Graph();G.add_edges_from(edges(F))
    lookup={norm(f):i for i,f in enumerate(F)};actions=[]
    for mp in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        A=[]
        for f in F:
            g=tuple(mp[v] for v in f);i=lookup.get(norm(g))
            if i is None:break
            r=F[i].index(g[0]);h=1 if F[i][(r+1)%13]==g[1] else -1
            A.append((i,r,h))
        if len(A)==12:actions.append(A)
    assert len(actions)==2
    seen=set()
    for a,b,t,h in itertools.product(range(12),range(12),range(13),(-1,1)):
        seed=(a,b,t,h)
        if seed in seen:continue
        for P,Q in itertools.product(actions,repeat=2):
            i,r,d=P[a];j,s,e=Q[b];hh=e*h*d;tt=(s+e*t-hh*r)%13
            seen.update(((i,j,tt,hh),(j,i,(-hh*tt)%13,hh)))
        fs=double(seed)
        if alpha(123,edges(fs))==56:yield seed,fs
    assert len(seen)==3744
def flips(fs):
    sides=defaultdict(list)
    for i,f in enumerate(fs):
        for u,v in pairs(f):sides[edge(u,v)].append(i)
    sharedby=defaultdict(set)
    for e,ij in sides.items():sharedby[tuple(ij)].add(e)
    incid=Counter(v for f in fs for v in f)
    for (i,j),shared in sharedby.items():
        f,g=fs[i],fs[j];d=len(shared);q=13-d
        if q<2 or len(set(f)&set(g))!=d+1:continue
        flags=[edge(u,v) in shared for u,v in pairs(f)]
        starts=[t for t in range(13) if flags[t] and not flags[t-1]]
        if len(starts)!=1:continue
        s=starts[0];fr=f[s:]+f[:s];old=fr[:d+1];x,y=old[0],old[-1];mid=old[1:-1]
        if any(incid[v]!=2 for v in mid):continue
        l=g.index(x);sg=-1 if g[(l+1)%13]==old[1] else 1
        arc=tuple(g[(l+sg*t)%13] for t in range(q+1))
        assert arc[-1]==y
        B=arc[:-1]+fr[d:];base=set(sides)-shared
        assert len(B)==len(set(B))==2*q
        for p in range(1,q):
            u,v=B[p],B[p+q]
            if d==1 and edge(u,v) in base:continue
            path=(u,)+mid+(v,)
            yield ea(itertools.chain(base,(edge(x,y) for x,y in zip(path,path[1:])))),(old,u,v)

seen=set();raw=0;seeds=0;hist=Counter();by_alpha=Counter();hard=[]
maxnodes=0;examples=[]
for seed,fs in seedit():
    seeds+=1
    for es,mv in flips(fs):
        raw+=1;k=key(es)
        if k in seen:continue
        seen.add(k)
        z,n=color(es,15000)
        hist[z]+=1;maxnodes=max(maxnodes,n)
        if z!=1:
            hard.append((z,k,es,seed,mv))
            if len(examples)<3:examples.append((z,seed,mv))
    if seeds%75==0:
        print("progress",seeds,len(seen),dict(hist),round(time.monotonic()-start,1),flush=True)
assert seeds==286 and raw==116232 and len(seen)==7370
print("complete initial C11 pass",dict(hist),"largest node count",maxnodes,
      "non-color/timeout examples",examples,"elapsed",round(time.monotonic()-start,2),flush=True)
unresolved=[]
for z,k,es,seed,mv in hard:
    if z<0 and time.monotonic()-start<246:
        zz,n=color(es,1500000)
        hist[z]-=1;hist[zz]+=1;z=zz;maxnodes=max(maxnodes,n)
    if z!=1:
        a=alpha(123,es.tolist());by_alpha[z,a]+=1;unresolved.append((z,a,seed,mv,es))
print("one-flip C11 status (1=certificate,0=proved no C11 map,-1=timeout)",sorted(hist.items()),
      "uncolored by (status,alpha)",sorted(by_alpha.items()),"max nodes",maxnodes,flush=True)
for z,a,seed,mv,es in unresolved[:2]:
    print("uncolored representative",z,a,seed,mv,"edges",sorted(map(tuple,es.tolist())),flush=True)
print("elapsed",round(time.monotonic()-start,2),flush=True)
```
