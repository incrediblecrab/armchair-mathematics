```python
import ctypes as C
import heapq
import itertools
import os
import subprocess
import tempfile
import time
from collections import Counter, defaultdict

import networkx as nx
import numpy as np

start = time.monotonic()
tmp = tempfile.TemporaryDirectory(prefix="fliprun_")
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <vector>
#include <utility>
using namespace std;
using U=unsigned __int128;
using L=unsigned long long;
static U bit(int v){return U(1)<<v;}
static int low(U x){return (L)x?__builtin_ctzll((L)x):64+__builtin_ctzll((L)(x>>64));}
static int pop(U x){return __builtin_popcountll((L)x)+__builtin_popcountll((L)(x>>64));}
extern "C" int odd(int n,int m,const int* e){
    U a[128],b[128];
    for(int v=0;v<n;v++)a[v]=bit(v);
    for(int t=1;t<=13;t++){
        fill(b,b+n,U(0));
        for(int i=0;i<2*m;i+=2){
            int u=e[i],v=e[i+1];b[u]|=a[v];b[v]|=a[u];
        }
        if(t%2)for(int v=0;v<n;v++)if(b[v]&bit(v))return t;
        copy(b,b+n,a);
    }
    return 14;
}
struct V{int a=0;U c=1,y=0,z=0;};
struct Msg{vector<int> s,ch;vector<V> tab;};
extern "C" int dp(int n,int m,const int* e,const int* w,L* out){
    U g[128]={},orig[128],alive=bit(n)-1;
    for(int i=0;i<2*m;i+=2){int u=e[i],v=e[i+1];g[u]|=bit(v);g[v]|=bit(u);}
    copy(g,g+n,orig);
    vector<Msg>M(n);vector<int>order,rank(n);
    for(int i=0;i<n;i++){
        int u=-1,best=999;
        for(U t=alive;t;t&=t-1){int v=low(t),d=pop(g[v]);if(d<best){best=d;u=v;}}
        if(best>18)return -1;
        alive^=bit(u);order.push_back(u);rank[u]=i;
        for(U t=g[u];t;t&=t-1){int v=low(t);M[u].s.push_back(v);g[v]=(g[v]|g[u])&~(bit(v)|bit(u));}
    }
    V result;
    for(int u:order){
        auto &S=M[u].s,&ch=M[u].ch;auto &tab=M[u].tab;
        int N=1<<S.size(),pos[128],forbid=0;pos[u]=0;
        for(unsigned j=0;j<S.size();j++){pos[S[j]]=j+1;if(orig[u]&bit(S[j]))forbid|=1<<j;}
        vector<vector<int>>proj;
        for(int v:ch){
            vector<int> p(2*N);
            for(unsigned j=0;j<M[v].s.size();j++){
                int k=pos[M[v].s[j]];
                for(int t=0;t<2*N;t++)p[t]|=((t>>k)&1)<<j;
            }
            proj.push_back(move(p));
        }
        tab.resize(N);
        for(int a=0;a<N;a++){
            V best;best.a=-1;
            for(int b=0;b<=1;b++){
                if(b&&(a&forbid))continue;
                V q;q.a=b*w[u];(b?q.y:q.z)=bit(u);
                for(unsigned j=0;j<ch.size();j++){
                    auto &p=M[ch[j]].tab[proj[j][2*a+b]];
                    q.a+=p.a;q.c*=p.c;q.y|=p.y;q.z|=p.z;
                }
                if(q.a>best.a)best=q;
                else if(q.a==best.a){best.c+=q.c;best.y|=q.y;best.z|=q.z;}
            }
            tab[a]=best;
        }
        if(S.empty()){
            result.a+=tab[0].a;result.c*=tab[0].c;result.y|=tab[0].y;result.z|=tab[0].z;
        }else{
            int v=*min_element(S.begin(),S.end(),[&](int a,int b){return rank[a]<rank[b];});
            M[v].ch.push_back(u);
        }
    }
    int j=0;for(U x:{result.c,result.y,result.z}){out[j++]=(L)x;out[j++]=(L)(x>>64);}
    return result.a;
}
using Path=array<int,3>;
struct Canon{
    vector<vector<pair<int,int>>> adj;vector<Path> paths;
    string rec(vector<int> c){
        int n=c.size(),k=*max_element(c.begin(),c.end())+1;
        for(;;){
            vector<vector<int>> sig(n);vector<int> perm(n);
            for(int v=0;v<n;v++){
                perm[v]=v;
                for(auto [u,d]:adj[v])sig[v].push_back(256*d+c[u]);
                sort(sig[v].begin(),sig[v].end());sig[v].insert(sig[v].begin(),c[v]);
            }
            sort(perm.begin(),perm.end(),[&](int a,int b){return sig[a]<sig[b];});
            int s=0;for(int j=0;j<n;j++){if(j&&sig[perm[j]]!=sig[perm[j-1]])s++;c[perm[j]]=s;}
            if(s+1==k)break;
            k=s+1;
        }
        if(k==n){
            vector<Path> code;
            for(auto [u,v,d]:paths)code.push_back({min(c[u],c[v]),max(c[u],c[v]),d});
            sort(code.begin(),code.end());string s;s+=char(n);
            for(auto p:code)for(int x:p)s+=char(x);
            return s;
        }
        vector<int> cnt(k);for(int a:c)cnt[a]++;
        int i=-1;for(int j=0;j<k;j++)if(cnt[j]>1&&(i<0||cnt[j]<cnt[i]))i=j;
        string best;
        for(int v=0;v<n;v++)if(c[v]==i){
            auto cc=c;cc[v]=k;auto z=rec(move(cc));if(best.empty()||z<best)best=move(z);
        }
        return best;
    }
};
extern "C" int canon(int n,int m,const int* e,unsigned char* out){
    vector<vector<pair<int,int>>>adj(n);vector<bool>used(m);
    for(int i=0;i<m;i++){int u=e[2*i],v=e[2*i+1];adj[u].push_back({v,i});adj[v].push_back({u,i});}
    vector<int> id(n,-1);int b=0;
    for(int v=0;v<n;v++)if(adj[v].size()!=2)id[v]=b++;
    if(!b)return -1;
    Canon C;C.adj.resize(b);
    for(int s=0;s<n;s++)if(id[s]>=0)for(auto [v,i]:adj[s]){
        if(used[i])continue;
        int d=1;used[i]=true;
        while(id[v]<0){
            auto [w,j]=adj[v][0].second==i?adj[v][1]:adj[v][0];
            if(used[j])return -2;
            used[j]=true;i=j;v=w;d++;
        }
        int a=id[s],z=id[v];C.paths.push_back({a,z,d});
        C.adj[a].push_back({z,d});C.adj[z].push_back({a,d});
    }
    if(count(used.begin(),used.end(),false))return -3;
    auto s=C.rec(vector<int>(b,0));copy(s.begin(),s.end(),out);return s.size();
}
'''
with open(os.path.join(tmp.name, "f.cpp"), "w") as f:
    f.write(src)
so = os.path.join(tmp.name, "f.so")
subprocess.run(["g++", "-O3", "-std=c++17", "-shared", "-fPIC",
                os.path.join(tmp.name, "f.cpp"), "-o", so], check=True)
lib = C.CDLL(so)
P = np.ctypeslib.ndpointer(np.int32, flags="C_CONTIGUOUS")
lib.odd.argtypes = [C.c_int,C.c_int,P]
lib.dp.argtypes = [C.c_int,C.c_int,P,P,C.POINTER(C.c_ulonglong)]
lib.canon.argtypes = [C.c_int,C.c_int,P,C.c_void_p]
buf = C.create_string_buffer(1024)
out = (C.c_ulonglong*6)()
unit = np.ones(123,np.int32)
def ea(es):
    return np.ascontiguousarray(list(es),dtype=np.int32)
def key(es,n=123):
    size=lib.canon(n,len(es),es,buf)
    assert 0<size<=len(buf)
    return buf.raw[:size]
def og(es,n=123):
    return lib.odd(n,len(es),es)
def profile(es,w=unit):
    n=len(w)
    a=lib.dp(n,len(es),es,w,out)
    assert a>=0
    count,yes,no=[int(out[i])+(int(out[i+1])<<64) for i in (0,2,4)]
    full=(1<<n)-1
    assert (yes|no)==full and count>0
    return a,count,full^no,full^yes

def edge(u,v):
    return (u,v) if u<v else (v,u)
def pairs(f):
    return zip(f,f[1:]+f[:1])
def edges(fs):
    return {edge(u,v) for f in fs for u,v in pairs(f)}
def makeH():
    fs=[]
    for s in range(2):
        a,b,c,d=[(s+j)%4 for j in range(4)]
        t=4+32*s
        p,q,r,x,y,z=range(t,t+6)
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
def norm(f):
    i=f.index(min(f))
    return min(tuple(f[(i+h*j)%len(f)] for j in range(len(f))) for h in (1,-1))
def seed_list():
    H=nx.Graph()
    H.add_edges_from(edges(F))
    assert nx.check_planarity(H)[0] and len(H)==68 and H.number_of_edges()==78
    lookup={norm(f):i for i,f in enumerate(F)}
    actions=[]
    for mp in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter():
        A=[]
        for f in F:
            g=tuple(mp[v] for v in f)
            i=lookup.get(norm(g))
            if i is None:break
            r=F[i].index(g[0]);h=1 if F[i][(r+1)%13]==g[1] else -1
            A.append((i,r,h))
        if len(A)==12:actions.append(A)
    assert len(actions)==2
    seen=set();seeds=[];hist=Counter()
    for a,b,t,h in itertools.product(range(12),range(12),range(13),(-1,1)):
        seed=(a,b,t,h)
        if seed in seen:continue
        orb=set()
        for P,Q in itertools.product(actions,repeat=2):
            i,r,d=P[a];j,s,e=Q[b];hh=e*h*d;tt=(s+e*t-hh*r)%13
            orb.update(((i,j,tt,hh),(j,i,(-hh*tt)%13,hh)))
        assert not orb.intersection(seen)
        seen.update(orb)
        es=ea(edges(double(seed)))
        assert len(es)==143 and og(es)==13
        val=profile(es)[0];hist[val]+=len(orb)
        if val==56:seeds.append(seed)
    assert hist=={56:2112,57:1408,58:128,59:96} and len(seeds)==286
    return seeds

def flips(fs):
    sides=defaultdict(list)
    for i,f in enumerate(fs):
        for u,v in pairs(f):sides[edge(u,v)].append(i)
    sharedby=defaultdict(set)
    for e,ij in sides.items():
        assert len(ij)==2 and ij[0]!=ij[1]
        sharedby[tuple(ij)].add(e)
    incid=Counter(v for f in fs for v in f)
    for (i,j),shared in sharedby.items():
        f,g=fs[i],fs[j]
        d=len(shared);q=13-d
        if q<2 or len(set(f)&set(g))!=d+1:continue
        flags=[edge(u,v) in shared for u,v in pairs(f)]
        starts=[t for t in range(13) if flags[t] and not flags[t-1]]
        if len(starts)!=1:continue
        s=starts[0];fr=f[s:]+f[:s];old=fr[:d+1]
        x,y=old[0],old[-1];mid=old[1:-1]
        if any(incid[v]!=2 for v in mid):continue
        l=g.index(x);sg=-1 if g[(l+1)%13]==old[1] else 1
        arc=tuple(g[(l+sg*t)%13] for t in range(q+1))
        assert arc[-1]==y
        B=arc[:-1]+fr[d:]
        assert len(B)==len(set(B))==2*q and B[q]==y
        base=set(sides).difference(shared)
        for p in range(1,q):
            R=B[p:]+B[:p];u,v=R[0],R[q]
            if d==1 and edge(u,v) in base:continue
            path=(u,)+mid+(v,)
            es=ea(itertools.chain(base,(edge(x,y) for x,y in zip(path,path[1:]))))
            new=list(fs);new[i]=R[:q+1]+mid[::-1];new[j]=R[q:]+R[:1]+mid
            yield es,tuple(new),(old,u,v)

def check_hit(fs,seed,seq,es,a,always,never):
    if not (a<56 or (a==56 and (always or never))):return
    w=unit.copy()
    if a==56:
        mask=always or never
        v=(mask&-mask).bit_length()-1
        w[v]=0 if always else 2
    A=profile(es,w)[0];W=int(w.sum())
    G=nx.Graph();G.add_edges_from(map(tuple,es.tolist()))
    assert G.number_of_edges()==143 and len(G)==123 and not nx.number_of_selfloops(G)
    assert edges(fs)==set(map(tuple,es.tolist())) and nx.check_planarity(G)[0]
    D=nx.Graph()
    for u,v in G.edges:
        D.add_edges_from(((u,123+v),(v,123+u)))
    assert min(nx.shortest_path_length(D,v,123+v) for v in G)==13
    assert 5*W>11*A
    print("HIT seed",seed,"moves",seq,"weights differing from one",
          [(v,int(z)) for v,z in enumerate(w) if z!=1],"W,A",W,A,flush=True)
    print("HIT EDGES",sorted(edges(fs)),flush=True)
    raise SystemExit

# Independent small-instance check of max/count/intersection/complement-of-union.
for n in range(5,12):
    G=nx.gnp_random_graph(n,.36,seed=n)
    es=ea(G.edges);w=np.arange(n,dtype=np.int32)%3
    opt=[];best=-1
    for s in range(1<<n):
        if any((s>>u)&(s>>v)&1 for u,v in G.edges):continue
        z=sum(int(w[v]) for v in range(n) if (s>>v)&1)
        if z>best:best=z;opt=[]
        if z==best:opt.append(s)
    yes=0;always=(1<<n)-1
    for s in opt:yes|=s;always&=s
    assert profile(es,w)==(best,len(opt),always,((1<<n)-1)^yes)
seeds=seed_list()
print("verified seed orbits",len(seeds),"elapsed",round(time.monotonic()-start,2),flush=True)
seedkeys={key(ea(edges(double(s)))) for s in seeds}
print("abstract seed types",len(seedkeys),flush=True)
seen=set()
beamwidth=18
serial=0
def search(parents,depth,deadline=False):
    global serial
    beam=[];hist=Counter();raw=Counter();rng=[None,None];done=0
    best_example=None
    for seed,seq,fs in parents:
        if deadline and time.monotonic()-start>265:break
        for es,new,move in flips(fs):
            o=og(es);raw[o]+=1
            if o!=13:continue
            k=key(es)
            if k in seen:continue
            seen.add(k)
            a,c,always,never=profile(es)
            hist[a]+=1
            check_hit(new,seed,seq+(move,),es,a,always,never)
            if a!=56:continue
            if rng[0] is None or c<rng[0]:
                rng[0]=c;best_example=(seed,seq+(move,))
            rng[1]=max(rng[1] or 0,c)
            if k in seedkeys:continue
            serial+=1
            if len(beam)<beamwidth or c< -beam[0][0]:
                item=(-c,-serial,seed,seq+(move,),new)
                if len(beam)<beamwidth:heapq.heappush(beam,item)
                else:heapq.heapreplace(beam,item)
        done+=1
    nextp=[(s,q,f) for _,_,s,q,f in sorted(beam,reverse=True)]
    return nextp,done,hist,raw,rng,best_example

parents=[(s,(),double(s)) for s in seeds]
parents,done,hist,raw,rng,ex=search(parents,1)
print("DEPTH 1 COMPLETE",done,"raw odd girth",sorted(raw.items()),
      "nonisomorphic legal by alpha",sorted(hist.items()),
      "max-set multiplicity range for 56",rng,"min example",ex,
      "number isomorphic to a seed",len(seen&seedkeys),
      "elapsed",round(time.monotonic()-start,2),flush=True)
seen.update(seedkeys)
total=Counter();deepraw=Counter();expanded=0;deepmin=None
record=min(rng[0] or 10**50,10**50)
for depth in range(2,81):
    if not parents or time.monotonic()-start>265:break
    parents,done,hist,raw,rng,ex=search(parents,depth,True)
    total.update(hist);deepraw.update(raw);expanded+=done
    if rng[0] is not None and (deepmin is None or rng[0]<deepmin):deepmin=rng[0]
    if depth<=5 or depth%10==0 or (rng[0] is not None and rng[0]<record):
        print("depth",depth,"expanded",done,"new by alpha",sorted(hist.items()),
              "multiplicity range",rng,"elapsed",round(time.monotonic()-start,2),flush=True)
    if rng[0] is not None and rng[0]<record:
        record=rng[0]
        if depth<=20:print("record seed and moves",ex,flush=True)
print("DEEP TOTAL expanded",expanded,"new nonisomorphic by alpha",sorted(total.items()),
      "raw odd girths",sorted(deepraw.items()),"minimum count at alpha 56",deepmin,
      "certificates found",0,"elapsed",round(time.monotonic()-start,2),flush=True)
```
