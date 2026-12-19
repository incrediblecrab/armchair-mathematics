```python
import os, sys, subprocess, ctypes as ct, pickle, time, random
import numpy as np
from collections import Counter, defaultdict
root="/tmp/faceflip_77zz176f"
sys.path.insert(0,root)
from research import *
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <vector>
#include <utility>
using namespace std;
using U=unsigned __int128;
using ull=unsigned long long;
static U bit(int i){return U(1)<<i;}
static int pop(U x){return __builtin_popcountll((ull)x)+__builtin_popcountll((ull)(x>>64));}
static int low(U x){return (ull)x?__builtin_ctzll((ull)x):64+__builtin_ctzll((ull)(x>>64));}

extern "C" int odd(int n,int m,const int* e,int limit){
    // Bit u propagates from (u,0) in the parity double cover.
    U a[128],b[128];
    for(int v=0;v<n;v++) a[v]=bit(v);
    for(int t=1;t<=limit;t++){
        fill(b,b+n,U(0));
        for(int i=0;i<2*m;i+=2){
            int u=e[i],v=e[i+1]; b[u]|=a[v]; b[v]|=a[u];
        }
        if(t%2) for(int v=0;v<n;v++) if(b[v]&bit(v))return t;
        copy(b,b+n,a);
    }
    return limit+1;
}

struct Val { int val=0; U cnt=1,yes=0,no=0; };
struct Msg {vector<int> s; vector<Val> tab;};
extern "C" int profile(int n,int m,const int* e,const int* weight,ull* out){
    U g[128]={},orig[128]={},alive=bit(n)-1;
    for(int k=0;k<2*m;k+=2){int u=e[k],v=e[k+1];g[u]|=bit(v);g[v]|=bit(u);}
    copy(g,g+n,orig);
    vector<Msg> msg(n);
    vector<vector<int>> child(n);
    vector<int> order,rank(n);
    for(int i=0;i<n;i++){
        int u=-1,best=10000;
        for(U t=alive;t;t&=t-1){int v=low(t),d=pop(g[v]);if(d<best){best=d;u=v;}}
        if(best>18)return -1;
        alive^=bit(u);order.push_back(u);rank[u]=i;
        for(U t=g[u];t;t&=t-1){
            int v=low(t);msg[u].s.push_back(v);
            g[v]=(g[v]|g[u])&~(bit(v)|bit(u));
        }
    }
    Val result;
    for(int u:order){
        auto& S=msg[u].s;
        int N=1<<S.size(),pos[128],forbid=0;
        pos[u]=0;
        for(int j=0;j<(int)S.size();j++){
            pos[S[j]]=j+1;if(orig[u]&bit(S[j]))forbid|=1<<j;
        }
        vector<vector<int>> proj;
        for(int v:child[u]){
            vector<int> p(2*N,0);
            for(int j=0;j<(int)msg[v].s.size();j++){
                int k=pos[msg[v].s[j]];
                for(int t=0;t<2*N;t++)p[t]|=((t>>k)&1)<<j;
            }
            proj.push_back(move(p));
        }
        auto& tab=msg[u].tab;tab.resize(N);
        for(int a=0;a<N;a++){
            Val best;best.val=-1;best.cnt=0;
            for(int b=0;b<=1;b++){
                if(b&&(a&forbid))continue;
                Val z;z.val=b*weight[u];(b?z.yes:z.no)=bit(u);
                for(int j=0;j<(int)child[u].size();j++){
                    const Val& p=msg[child[u][j]].tab[proj[j][2*a+b]];
                    z.val+=p.val;z.cnt*=p.cnt;z.yes|=p.yes;z.no|=p.no;
                }
                if(z.val>best.val)best=z;
                else if(z.val==best.val){best.cnt+=z.cnt;best.yes|=z.yes;best.no|=z.no;}
            }
            tab[a]=best;
        }
        if(!S.empty()){
            int p=*min_element(S.begin(),S.end(),[&](int a,int b){return rank[a]<rank[b];});
            child[p].push_back(u);
        }else{
            result.val+=tab[0].val;result.cnt*=tab[0].cnt;
            result.yes|=tab[0].yes;result.no|=tab[0].no;
        }
    }
    int j=0;for(U x:{result.cnt,result.yes,result.no}){out[j++]=(ull)x;out[j++]=(ull)(x>>64);}
    return result.val;
}

using Path=array<int,3>;
struct Canon {
    vector<vector<pair<int,int>>> adj;
    vector<Path> paths;
    string rec(vector<int> c){
        int n=c.size(),k=*max_element(c.begin(),c.end())+1;
        for(;;){
            vector<vector<int>> sig(n);vector<int> perm(n);
            for(int v=0;v<n;v++){
                perm[v]=v;
                for(auto [u,d]:adj[v])sig[v].push_back(256*d+c[u]);
                sort(sig[v].begin(),sig[v].end());
                sig[v].insert(sig[v].begin(),c[v]);
            }
            sort(perm.begin(),perm.end(),[&](int a,int b){return sig[a]<sig[b];});
            int s=0;
            for(int j=0;j<n;j++){
                if(j&&sig[perm[j]]!=sig[perm[j-1]])s++;
                c[perm[j]]=s;
            }
            if(s+1==k)break;
            k=s+1;
        }
        if(k==n){
            vector<Path> code;
            for(auto [u,v,d]:paths)code.push_back({min(c[u],c[v]),max(c[u],c[v]),d});
            sort(code.begin(),code.end());string s;s+=char(n);
            for(auto p:code)for(int a:p)s+=char(a);
            return s;
        }
        vector<int> cnt(k);for(int a:c)cnt[a]++;
        int targ=-1;
        for(int i=0;i<k;i++)if(cnt[i]>1&&(targ<0||cnt[i]<cnt[targ]))targ=i;
        string best;
        for(int i=0;i<n;i++)if(c[i]==targ){
            auto cc=c;cc[i]=k;auto z=rec(move(cc));if(best.empty()||z<best)best=move(z);
        }
        return best;
    }
};
extern "C" int canon(int n,int m,const int* e,unsigned char* out){
    vector<vector<pair<int,int>>> adj(n);vector<bool> used(m,false);
    for(int i=0;i<m;i++){
        int u=e[2*i],v=e[2*i+1];adj[u].push_back({v,i});adj[v].push_back({u,i});
    }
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
        int a=id[s],z=id[v];
        C.paths.push_back({a,z,d});C.adj[a].push_back({z,d});C.adj[z].push_back({a,d});
    }
    if(count(used.begin(),used.end(),false))return -3;
    auto s=C.rec(vector<int>(b,0));copy(s.begin(),s.end(),out);return s.size();
}
'''
with open(root+"/fast.cpp","w") as f:f.write(cpp)
subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",root+"/fast.cpp","-o",root+"/fast.so"],check=True)
py=r'''
import ctypes as ct, os
from research import *
lib=ct.CDLL(os.path.join(os.path.dirname(__file__),"fast.so"))
P=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
lib.odd.argtypes=[ct.c_int,ct.c_int,P,ct.c_int]
lib.profile.argtypes=[ct.c_int,ct.c_int,P,P,ct.POINTER(ct.c_ulonglong)]
lib.canon.argtypes=[ct.c_int,ct.c_int,P,ct.c_void_p]

def ea(es):
    return np.ascontiguousarray(es,dtype=np.int32)
def og(es,n=123):
    assert 0<n<128
    return lib.odd(n,len(es),es,13)
def key(es,n=123):
    buf=ct.create_string_buffer(1+3*len(es))
    size=lib.canon(n,len(es),es,buf)
    assert size>0
    return buf.raw[:size]
unit=np.ones(123,np.int32)
def prof(es,n=123,w=None):
    if w is None:w=unit if n==123 else np.ones(n,np.int32)
    assert 0<n<128 and len(w)==n and min(w)>=0
    out=(ct.c_ulonglong*6)()
    a=lib.profile(n,len(es),es,ea(w),out)
    assert a>=0
    C,Y,N=[int(out[i])+(int(out[i+1])<<64) for i in (0,2,4)]
    full=(1<<n)-1
    assert (Y|N)==full and C>0
    return a,C,full^N,full^Y  # optimum, multiplicity, always, never

def flips(fs):
    sides=defaultdict(list)
    for i,f in enumerate(fs):
        for u,v in zip(f,f[1:]+f[:1]):sides[edge(u,v)].append(i)
    pairs=defaultdict(set)
    for e,ij in sides.items():
        assert len(ij)==2 and ij[0]!=ij[1]
        pairs[tuple(ij)].add(e)
    for (i,j),shared in pairs.items():
        f,g=fs[i],fs[j]
        if len(f)!=13 or len(g)!=13:continue
        d=len(shared);q=13-d
        if q<2 or len(set(f)&set(g))!=d+1:continue
        flags=[edge(f[t],f[(t+1)%13]) in shared for t in range(13)]
        starts=[t for t in range(13) if flags[t] and not flags[t-1]]
        if len(starts)!=1:continue
        s=starts[0]; fr=f[s:]+f[:s]
        old=fr[:d+1]; x,y=old[0],old[-1]; mid=old[1:-1]
        # Interior vertices can meet only these two faces in this cellular embedding.
        if any(sum(v in face for face in fs)!=2 for v in mid):continue
        l=g.index(x);sg=-1 if g[(l+1)%13]==old[1] else 1
        arc=tuple(g[(l+sg*t)%13] for t in range(q+1))
        assert arc[-1]==y
        B=arc[:-1]+fr[d:]
        assert len(B)==len(set(B))==2*q and B[q]==y
        for p in range(1,q):
            u,v=B[p],B[p+q]
            if d==1 and edge(u,v) in sides:continue
            R=B[p:]+B[:p];new=list(fs)
            new[i]=R[:q+1]+mid[::-1]
            new[j]=R[q:]+R[:1]+mid
            yield (old,u,v),tuple(new)
'''
with open(root+"/engine.py","w") as f:f.write(py)
from engine import *
for n in range(5,12):
    G=nx.gnp_random_graph(n,.36,seed=n)
    es=ea(list(G.edges))
    w=np.array([i%3 for i in range(n)],dtype=np.int32)
    good=[s for s in range(1<<n) if all(not((s>>u)&(s>>v)&1) for u,v in G.edges)]
    scores=[sum(int(w[v]) for v in range(n) if s>>v&1) for s in good]
    a=max(scores); opt=[s for s,z in zip(good,scores) if z==a]
    import functools,operator
    assert prof(es,n,w)==(a,len(opt),functools.reduce(operator.and_,opt),((1<<n)-1)^functools.reduce(operator.or_,opt))
seeds=pickle.load(open(root+"/seeds.pkl","rb"))
rng=random.Random(301)
t=time.monotonic();counts=Counter();hist=Counter();examples=[];seen=set()
for seed in seeds[:4]:
    fs=double(seed); es=ea(edges(fs))
    perm=list(range(123));rng.shuffle(perm)
    assert key(es)==key(ea([(perm[u],perm[v]) for u,v in es]))
    assert prof(es)[0]==56
    for move,new in flips(fs):
        es=ea(edges(new));o=og(es);counts[o]+=1
        assert len(es)==143
        if o!=13:continue
        k=key(es)
        if k in seen:continue
        seen.add(k);a,c,always,never=prof(es)
        hist[(a,bool(always),bool(never))]+=1
        if len(examples)<4:examples.append((seed,move,a,c,always.bit_count(),never.bit_count()))
print("first four seeds: raw parity-cover distances",sorted(counts.items()))
print("nonisomorphic legal outcomes (alpha,always?,never?)",sorted(hist.items()))
print("sample profiles",examples,"seconds",round(time.monotonic()-t,3))
```
