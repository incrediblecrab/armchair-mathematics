```python
import ctypes as ct
import itertools
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx

seeds = r"""MHCIIiRhTkXHuczG?
M@DJTMIjEc}cuOy??
M@DJTMIjEc}cuOS[?
M@DJTMIjEc}cuO_y?
M@DJTMIjEc}cuOPE?
M@DJTMksngZGy?d_?
M@DJTMksngZGy?Wa?
M@DJTMksngZGy??j?
M@DJTMksngZGy?d__
M@DJTMksngZGy??j_
M@DJTMIsfhZGy?SW_
M@DJTMksngZG_sFA_
MHDU[icyTcY?Gp@F_
M@DlKZS{Us\?Spd@?
M@DlKZS{Us\?SpAl?
M@DJTMIsfh\?SXHL?
M@DJTMIsfh\?SXHL_
MheA@GUAqWX_rARB?
M?TslrDye_]?{AIj?
M?TslrDye_]?@UIj_
M?TslrDye_]?HUIj_
M@TS[iWxNQK[j`Kf?""".split()

cpp=r'''
#include <algorithm>
#include <array>
#include <vector>
#include <cstdint>
using namespace std;
using U=unsigned;
using V=uint64_t;
static int ix(U a){return __builtin_ctz(a);}
static int pc(U a){return __builtin_popcount(a);}
static bool path(const U*A,int i,U left,int k){
    U a=A[i]&left;
    if(k==1)return a;
    left&=~A[i];
    for(;a;a&=a-1)if(path(A,ix(a),left,k-1))return true;
    return false;
}
static bool p6(const U*A,int n){
    U f=(1u<<n)-1;
    for(int i=0;i<n;++i)if(path(A,i,f^(1u<<i),5))return true;
    return false;
}
static U flood(const U*A,U s,U m){
    U c=0;
    while(s){c|=s;U t=0;for(U b=s;b;b&=b-1)t|=A[ix(b)];s=t&m&~c;}
    return c;
}
static bool hard(const U*A,U m){
    while(pc(m)>=4){
        bool fold=false;
        for(U b=m;b&&!fold;b&=b-1){
            int i=ix(b);U d=A[i]&m;
            for(U a=d;a;a&=a-1)
                if(!(d&~(A[ix(a)]|(a&-a)))){m^=1u<<i;fold=true;break;}
        }
        if(!fold){
            for(U b=m;b;b&=b-1)if(A[ix(b)]&m)return true;
            return false;
        }
    }
    return false;
}
static bool resist(const U*A){
    const U f=16383; U C[14],S[14][14],E[14][14],M[14][14],L[128]={},R[128]={};
    for(int i=0;i<14;++i){
        C[i]=A[i]|(1u<<i);
        if(!hard(A,f^C[i]))return false;
    }
    for(int i=1;i<128;++i){L[i]=L[i&(i-1)]|C[ix(i)];R[i]=R[i&(i-1)]|C[7+ix(i)];}
    for(int i=0;i<14;++i)for(int j=0;j<14;++j)
        if(!(S[i][j]=f&~(C[i]|C[j])))return false;
    for(;;){
        for(int i=0;i<14;++i)for(int j=0;j<14;++j)E[i][j]=L[S[i][j]&127]|R[S[i][j]>>7];
        for(int i=0;i<14;++i){
            copy(E[i],E[i]+14,M[i]);
            for(U b=A[i];b;b&=b-1)for(int j=0;j<14;++j)M[i][j]&=E[ix(b)][j];
        }
        bool stable=true;
        for(int i=0;i<14;++i)for(int j=0;j<=i;++j){
            U z=S[i][j];for(U b=C[j];b&&z;b&=b-1)z&=M[i][ix(b)];
            if(!z)return false;
            stable&=(z==S[i][j]);S[i][j]=S[j][i]=z;
        }
        if(stable)return true;
    }
}
static vector<V> ans;
extern "C" int extend3(const U*H){
    const U f=2047,x=2048,y=4096,z=8192;
    ans.clear();U A[14]={},at7=0,at6=0,at5=0;
    vector<pair<U,U>> folds;
    for(int i=0;i<11;++i){
        int d=pc(H[i]);U b=1u<<i;
        if(d>=7)at7|=b;if(d>=6)at6|=b;if(d>=5)at5|=b;
        for(int j=0;j<11;++j)if(i!=j&&!(H[i]&~(H[j]|(1u<<j))))folds.emplace_back(b,1u<<j);
    }
    vector<U> ms;
    for(U s=0;s<=f;++s){
        if((s&at7)||pc(s)>7)continue;
        for(int i=0;i<11;++i)A[i]=H[i]|((s>>i&1)?x:0);
        A[11]=s;if(!p6(A,12))ms.push_back(s);
    }
    int N=ms.size();
    vector<unsigned char> pair(N*N,0);
    for(int i=0;i<N;++i)for(int j=i;j<N;++j){
        U s=ms[i],t=ms[j];
        if(s&t&at6)continue;
        for(int a=0;a<11;++a)A[a]=H[a]|((s>>a&1)?x:0)|((t>>a&1)?y:0);
        for(int e=0;e<2;++e){
            if(pc(s)+e>7||pc(t)+e>7)continue;
            A[11]=s|(e?y:0);A[12]=t|(e?x:0);
            if(!p6(A,13))pair[i*N+j]|=1<<e;
        }
    }
    for(int i=0;i<N;++i)for(int j=i;j<N;++j){
        int ij=pair[i*N+j];if(!ij)continue;
        U s=ms[i],t=ms[j],must=0,avoid=0;
        for(auto ab:folds){
            U a=ab.first,b=ab.second;
            if(((s&a)&&!(s&b))||((t&a)&&!(t&b)))continue;
            must|=a;avoid|=b;
        }
        if(must&avoid)continue;
        for(int k=j;k<N;++k){
            U u=ms[k];int ik=pair[i*N+k],jk=pair[j*N+k];
            if(!ik||!jk||(u&must)!=must||(u&avoid)||(s&t&u&at5))continue;
            for(int a=0;a<11;++a)A[a]=H[a]|((s>>a&1)?x:0)|((t>>a&1)?y:0)|((u>>a&1)?z:0);
            for(int e=0;e<8;++e){
                int a=e&1,b=(e>>1)&1,c=e>>2;
                if(!(ij>>a&1)||!(ik>>b&1)||!(jk>>c&1))continue;
                if(pc(s)+a+b>7||pc(t)+a+c>7||pc(u)+b+c>7)continue;
                A[11]=s|(a?y:0)|(b?z:0);A[12]=t|(a?x:0)|(c?z:0);A[13]=u|(b?x:0)|(c?y:0);
                bool fold=false;
                for(int l=11;l<14&&!fold;++l)for(int m=0;m<14;++m)
                    if(l!=m&&(!(A[l]&~(A[m]|(1u<<m)))||!(A[m]&~(A[l]|(1u<<l))))){fold=true;break;}
                if(fold||flood(A,x,16383)!=16383||p6(A,14)||!resist(A))continue;
                ans.push_back(V(s)|(V(t)<<11)|(V(u)<<22)|(V(e)<<33));
            }
        }
    }
    return ans.size();
}
extern "C" V solution(int j){return ans[j];}
'''
def code(g):
    return nx.to_graph6_bytes(g,header=False).decode().strip()
def key(g):
    d=dict(g.degree())
    return tuple(sorted((d[i],tuple(sorted(d[j] for j in g[i]))) for i in g))
class Registry:
    def __init__(self):
        self.by=defaultdict(list)
        self.items=[]
    def add(self,g):
        t=key(g)
        if any(nx.is_isomorphic(g,h) for h in self.by[t]):return False
        self.by[t].append(g);self.items.append(g)
        return True

with tempfile.TemporaryDirectory() as td:
    wd=Path(td)
    (wd/"e.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-shared","-fPIC",str(wd/"e.cpp"),"-o",str(wd/"e.so")],check=True)
    lib=ct.CDLL(str(wd/"e.so"))
    lib.extend3.argtypes=[ct.POINTER(ct.c_uint)]
    lib.solution.argtypes=[ct.c_int]
    lib.solution.restype=ct.c_uint64
    found=Registry();parents=Registry()
    for c in seeds:assert found.add(nx.from_graph6_bytes(c.encode()))
    queue=[found.items[i] for i in [17,0,1,18,21,*[i for i in range(22) if i not in (0,1,17,18,21)]]]
    start=time.monotonic();j=0;hits=0
    while j<len(queue) and len(found.items)<29 and time.monotonic()-start<270:
        g=queue[j]
        for ds in itertools.combinations(g,3):
            h=g.copy();h.remove_nodes_from(ds)
            h=nx.convert_node_labels_to_integers(h,ordering="sorted")
            if not parents.add(h):continue
            H=(ct.c_uint*11)(*(sum(1<<l for l in h[i]) for i in range(11)))
            count=lib.extend3(H);hits+=count
            for z in range(count):
                w=lib.solution(z)
                a=h.copy();a.add_nodes_from((11,12,13))
                for l in range(3):
                    a.add_edges_from((i,11+l) for i in range(11) if w>>(11*l+i)&1)
                a.add_edges_from(edge for b,edge in enumerate(((11,12),(11,13),(12,13))) if w>>(33+b)&1)
                if found.add(a):
                    queue.insert(j+1,a)
                    print("NEW",len(found.items),code(a),max(dict(a.degree()).values()),flush=True)
            if len(found.items)==29 or time.monotonic()-start>=270:break
        j+=1
        print("processed",j,"base types",len(parents.items),"extensions",hits,"distinct",len(found.items),
              "seconds",round(time.monotonic()-start,1),flush=True)
    print("distribution",dict(Counter(max(dict(g.degree()).values()) for g in found.items)))
```
