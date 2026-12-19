```python
import ctypes as ct
import itertools
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx

# Each run has a fresh filesystem. Print every recovered target as graph6.
t0 = time.monotonic()
tmp = tempfile.TemporaryDirectory()
wd = Path(tmp.name)
cpp = r'''
#include <algorithm>
#include <vector>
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
static bool resist(const U*A,int n){
    U f=(1u<<n)-1,C[16],S[16][16],E[16][16],M[16][16],T[16][16];
    for(int i=0;i<n;++i){
        C[i]=A[i]|(1u<<i);
        if(!hard(A,f^C[i]))return false;
    }
    int h=n/2,lo=(1<<h)-1;
    U L[256]={},R[256]={};
    for(int i=1;i<=lo;++i)L[i]=L[i&(i-1)]|C[ix(i)];
    for(int i=1;i<(1<<(n-h));++i)R[i]=R[i&(i-1)]|C[h+ix(i)];
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)
        if(!(S[i][j]=f&~(C[i]|C[j])))return false;
    for(;;){
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            E[i][j]=L[S[i][j]&lo]|R[S[i][j]>>h];
        for(int i=0;i<n;++i){
            copy(E[i],E[i]+n,M[i]);
            for(U b=A[i];b;b&=b-1){
                int k=ix(b);for(int j=0;j<n;++j)M[i][j]&=E[k][j];
            }
        }
        bool stable=true;
        for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
            U z=S[i][j];for(U b=C[j];b&&z;b&=b-1)z&=M[i][ix(b)];
            if(!z)return false;
            stable&=(z==S[i][j]); T[i][j]=T[j][i]=z;
        }
        if(stable)return true;
        for(int i=0;i<n;++i)copy(T[i],T[i]+n,S[i]);
    }
}
extern "C" int extend(const U*H,int h,int ff,U*out){
    U f=(1u<<h)-1,x=1u<<h,A[16];int cnt=0;
    vector<char> ok(1<<h,1);
    // A P6 through the new vertex leaves a five-set of maximum degree two.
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
    for(U s=1;s<=f;++s)if(ok[s]){
        if(ff&&pc(s)>7)continue;
        if(!hard(H,f^s))continue;
        for(int i=0;i<h;++i)A[i]=H[i]|((s>>i&1)?x:0);
        A[h]=s;
        if(flood(A,x,f|x)!=(f|x))continue;
        if(ff){
            bool bad=false;
            for(int i=0;i<=h&&!bad;++i){
                if(pc(A[i])>7){bad=true;break;}
                for(int j=0;j<=h;++j)if(i!=j&&!(A[i]&~(A[j]|(1u<<j)))){
                    bad=true;break;
                }
            }
            if(bad)continue;
        }
        if(resist(A,h+1))out[cnt++]=s;
    }
    return cnt;
}
'''
(wd/"s.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-shared","-fPIC",str(wd/"s.cpp"),"-o",str(wd/"s.so")],check=True)
lib = ct.CDLL(str(wd/"s.so"))
P = ct.POINTER(ct.c_uint)
lib.extend.argtypes = [P,ct.c_int,ct.c_int,P]
lib.extend.restype = ct.c_int

def enc(g):
    return nx.to_graph6_bytes(g, header=False).decode().strip()
def dec(s):
    return nx.from_graph6_bytes(s.encode())
def key(g):
    d=dict(g.degree())
    return tuple(sorted((d[i],tuple(sorted(d[j] for j in g[i]))) for i in g))
class Registry:
    def __init__(self):
        self.by=defaultdict(list)
        self.items=[]
    def add(self,g):
        t=key(g)
        if any(nx.is_isomorphic(g,h) for h in self.by[t]): return False
        self.by[t].append(g)
        self.items.append(g)
        return True

def ext(g,ff):
    h=len(g)
    H=(ct.c_uint*h)(*(sum(1<<j for j in g[i]) for i in range(h)))
    out=(ct.c_uint*(1<<h))()
    k=lib.extend(H,h,ff,out)
    for s in out[:k]:
        a=g.copy()
        a.add_node(h)
        a.add_edges_from((i,h) for i in range(h) if s>>i&1)
        yield a

level={i:Registry() for i in range(10,15)}
parents={i:Registry() for i in range(11,15)}
def add(g):
    if level[len(g)].add(g) and len(g)==14:
        print("CORE",len(level[14].items),enc(g),max(dict(g.degree()).values()),flush=True)
def grow(g,n):
    if not parents[n].add(g): return
    for a in ext(g,int(n==14)): add(a)
def mutations(n):
    j=0
    while j<len(level[n].items) and time.monotonic()-t0<270:
        g=level[n].items[j];j+=1
        for i in g:
            h=g.copy();h.remove_node(i)
            grow(nx.convert_node_labels_to_integers(h,ordering="sorted"),n)
        if n==14 and len(level[n].items)==29: break

add(nx.petersen_graph())
add(dec("MHCIIiRhTkXHuczG?"))
mutations(14)
for n in range(11,15):
    if len(level[14].items)==29 or time.monotonic()-t0>270: break
    for h in level[n-1].items: grow(h,n)
    if n==14 or len(level[n].items)<{11:2,12:15,13:84}.get(n,0):
        mutations(n)
    print("order",n,"recovered",len(level[n].items),"seconds",round(time.monotonic()-t0,1),flush=True)
print("Recovered degree distribution:",dict(Counter(max(dict(g.degree()).values()) for g in level[14].items)))
for n in (11,12,13):
    if level[n].items and len(level[14].items)<29:
        print("LEVEL",n," ".join(map(enc,level[n].items)))
tmp.cleanup()
```
