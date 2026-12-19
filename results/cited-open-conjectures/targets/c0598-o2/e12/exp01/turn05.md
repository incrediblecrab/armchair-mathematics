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
MheA@GUAqWX_rARB?""".split()
cpp = r'''
#include <algorithm>
#include <vector>
#include <cstdint>
using namespace std;
using U=unsigned;
static int ix(U a){return __builtin_ctz(a);}
static int pc(U a){return __builtin_popcount(a);}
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
            for(U a=d;a;a&=a-1){
                int j=ix(a);
                if(!(d&~(A[j]|(1u<<j)))){m^=1u<<i;fold=true;break;}
            }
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
    for(int i=1;i<128;++i){
        L[i]=L[i&(i-1)]|C[ix(i)]; R[i]=R[i&(i-1)]|C[7+ix(i)];
    }
    for(int i=0;i<14;++i)for(int j=0;j<14;++j)
        if(!(S[i][j]=f&~(C[i]|C[j])))return false;
    for(;;){
        for(int i=0;i<14;++i)for(int j=0;j<14;++j)
            E[i][j]=L[S[i][j]&127]|R[S[i][j]>>7];
        for(int i=0;i<14;++i){
            copy(E[i],E[i]+14,M[i]);
            for(U b=A[i];b;b&=b-1){
                int k=ix(b);for(int j=0;j<14;++j)M[i][j]&=E[k][j];
            }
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
static bool path(const U*A,int i,U left,int k){
    U b=A[i]&left;
    if(k==1)return b;
    left&=~A[i];
    for(;b;b&=b-1)if(path(A,ix(b),left,k-1))return true;
    return false;
}
static bool p6(const U*A,int n){
    U f=(1u<<n)-1;
    for(int i=0;i<n;++i)if(path(A,i,f^(1u<<i),5))return true;
    return false;
}
static vector<U> sols;
extern "C" int extend2(const U*H){
    const U f=4095,x=4096,y=8192,F=16383;
    U A[14];sols.clear();
    int deg[12]; U full=0,one=0;
    for(int i=0;i<12;++i){
        deg[i]=pc(H[i]);if(deg[i]>=7)full|=1u<<i;
        if(deg[i]>=6)one|=1u<<i;
    }
    vector<char> ok(4096,1);
    for(U t=1;t<=f;++t)if(pc(t)==5){
        int twice=0;bool bad=false;
        for(U b=t;b;b&=b-1){int d=pc(H[ix(b)]&t);twice+=d;bad|=(d>2);}
        if(bad||(twice!=6&&twice!=8))continue;
        int need=5-twice/2;
        for(U s=t;s;s=(s-1)&t)if(pc(s)==need){
            bool good=true;
            for(U b=t;b;b&=b-1){
                int i=ix(b),d=pc(H[i]&t)+((s>>i)&1);good &= d>=1&&d<=2;
            }
            if(!good||flood(H,s,t)!=t)continue;
            U rem=f^t;
            for(U b=rem;;b=(b-1)&rem){ok[b|s]=0;if(!b)break;}
        }
    }
    vector<U> avail;
    for(U s=1;s<=f;++s)if(ok[s]&&!(s&full)&&pc(s)>=1&&pc(s)<=7)avail.push_back(s);
    vector<pair<int,int>> folds;
    for(int i=0;i<12;++i)for(int j=0;j<12;++j)
        if(i!=j&&!(H[i]&~(H[j]|(1u<<j))))folds.emplace_back(i,j);
    for(auto si=avail.begin();si!=avail.end();++si){
        U s=*si;
        for(auto ti=si+1;ti!=avail.end();++ti){
            U t=*ti;
            if((s&t&one)||!(s&~t)||!(t&~s))continue;
            bool bad=false;
            for(auto ij:folds){
                U i=1u<<ij.first,j=1u<<ij.second;
                if(!((s&i)&&!(s&j))&&!((t&i)&&!(t&j))){bad=true;break;}
            }
            if(bad)continue;
            for(int i=0;i<12;++i)A[i]=H[i]|((s>>i&1)?x:0)|((t>>i&1)?y:0);
            for(int edge=0;edge<2;++edge){
                if(pc(s)+edge>7||pc(t)+edge>7)continue;
                A[12]=s|(edge?y:0);A[13]=t|(edge?x:0);
                bool fold=false;
                for(int i=12;i<14&&!fold;++i)for(int j=0;j<12;++j){
                    if(!(A[i]&~(A[j]|(1u<<j)))||!(A[j]&~(A[i]|(1u<<i)))){
                        fold=true;break;
                    }
                }
                if(fold||flood(A,x,F)!=F||p6(A,14)||!resist(A))continue;
                sols.push_back(s|(t<<12)|(U(edge)<<24));
            }
        }
    }
    return sols.size();
}
extern "C" U solution(int j){return sols[j];}
'''
def code(g):
    return nx.to_graph6_bytes(g, header=False).decode().strip()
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

with tempfile.TemporaryDirectory() as tmp:
    wd=Path(tmp)
    (wd/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-shared","-fPIC",str(wd/"s.cpp"),"-o",str(wd/"s.so")],check=True)
    lib=ct.CDLL(str(wd/"s.so"))
    lib.extend2.argtypes=[ct.POINTER(ct.c_uint)]
    lib.solution.argtypes=[ct.c_int]
    lib.solution.restype=ct.c_uint
    found=Registry();parents=Registry()
    for c in seeds:assert found.add(nx.from_graph6_bytes(c.encode()))
    t0=time.monotonic();j=0;hits=0
    while j<len(found.items) and len(found.items)<29 and time.monotonic()-t0<265:
        # Prioritize the newly discovered cores after processing the first seed.
        g=found.items[j]
        for u,v in itertools.combinations(g,2):
            h=g.copy();h.remove_nodes_from([u,v])
            h=nx.convert_node_labels_to_integers(h,ordering="sorted")
            if not parents.add(h):continue
            H=(ct.c_uint*12)(*(sum(1<<l for l in h[i]) for i in range(12)))
            cnt=lib.extend2(H);hits+=cnt
            for z in range(cnt):
                w=lib.solution(z)
                a=h.copy();a.add_nodes_from((12,13))
                for i in range(12):
                    if w>>i&1:a.add_edge(i,12)
                    if w>>(12+i)&1:a.add_edge(i,13)
                if w>>24:a.add_edge(12,13)
                if found.add(a):
                    print("NEW",len(found.items),code(a),max(dict(a.degree()).values()),flush=True)
            if len(found.items)==29 or time.monotonic()-t0>=265:break
        j+=1
        print("processed",j,"base types",len(parents.items),"hits",hits,"distinct",len(found.items),
              "seconds",round(time.monotonic()-t0,1),flush=True)
    print("distribution",dict(Counter(max(dict(g.degree()).values()) for g in found.items)))
```
