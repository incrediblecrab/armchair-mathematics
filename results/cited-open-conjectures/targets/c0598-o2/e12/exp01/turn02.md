```python
from pathlib import Path
import subprocess, sys
work = Path("sivaraman14-bbfvdirm").resolve()
assert (work / "coretest.py").is_file()
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using namespace std;
using U=unsigned;
static int ix(U x){return __builtin_ctz(x);}
static int pc(U x){return __builtin_popcount(x);}
static U flood(const U *A,U seed,U allow){
    U seen=0;
    while(seed){
        seen|=seed;
        U t=0;
        for(U b=seed;b;b&=b-1)t|=A[ix(b)];
        seed=t&allow&~seen;
    }
    return seen;
}
static bool hardcomponent(const U *A,U s){
    if(pc(s)<4)return false;
    for(;;){
        bool changed=false;
        for(U u=s;u&&!changed;u&=u-1){
            int i=ix(u);
            U nb=A[i]&s;
            for(U b=nb;b;b&=b-1){
                int j=ix(b);
                if(!(nb&~(A[j]|(1u<<j)))){
                    s^=1u<<i;changed=true;break;
                }
            }
        }
        if(!changed)break;
        if(pc(s)<4)return false;
    }
    for(U b=s;b;b&=b-1)if(A[ix(b)]&s)return true;
    return false;
}
static bool resistant(const U *A,int n){
    U full=(1u<<n)-1,cl[16],S[16][16],E[16][16],M[16][16],T[16][16];
    for(int i=0;i<n;++i)cl[i]=A[i]|(1u<<i);
    for(int i=0;i<n;++i)
        if(!hardcomponent(A,full^cl[i]))return false;
    int h=n/2,lo=(1<<h)-1;
    U L[256]={},R[256]={};
    for(int i=1;i<(1<<h);++i)L[i]=L[i&(i-1)]|cl[ix(i)];
    for(int i=1;i<(1<<(n-h));++i)R[i]=R[i&(i-1)]|cl[h+ix(i)];
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)
        if(!(S[i][j]=full&~(cl[i]|cl[j])))return false;
    for(;;){
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            E[i][j]=L[S[i][j]&lo]|R[S[i][j]>>h];
        for(int i=0;i<n;++i){
            copy(E[i],E[i]+n,M[i]);
            for(U b=A[i];b;b&=b-1){
                int k=ix(b);
                for(int j=0;j<n;++j)M[i][j]&=E[k][j];
            }
        }
        bool stable=true;
        for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
            U z=S[i][j];
            for(U b=cl[j];b&&z;b&=b-1)z&=M[i][ix(b)];
            if(!z)return false;
            stable &= z==S[i][j];
            T[i][j]=T[j][i]=z;
        }
        if(stable)return true;
        for(int i=0;i<n;++i)copy(T[i],T[i]+n,S[i]);
    }
}
extern "C" int extensions(const U *H,int h,int ff,U *out){
    U full=(1u<<h)-1,x=1u<<h,A[16];int count=0;
    vector<char> ok(1<<h,1);
    // Enumerate all ways for a P6 to use the added vertex.
    for(U t=1;t<=full;++t)if(pc(t)==5){
        int twice=0;bool bad=false;
        for(U b=t;b;b&=b-1){
            int d=pc(H[ix(b)]&t);twice+=d;bad|=(d>2);
        }
        if(bad||(twice!=6&&twice!=8))continue;
        int need=5-twice/2;
        for(U s=t;s;s=(s-1)&t)if(pc(s)==need){
            bool good=true;
            for(U b=t;b;b&=b-1){
                int i=ix(b),d=pc(H[i]&t)+((s>>i)&1);
                good &= d>=1 && d<=2;
            }
            if(!good||flood(H,s,t)!=t)continue;
            U rem=full^t;
            for(U b=rem;;b=(b-1)&rem){
                ok[b|s]=0;if(!b)break;
            }
        }
    }
    for(U s=1;s<=full;++s)if(ok[s]){
        if(ff&&h==13&&pc(s)>7)continue;
        if(!hardcomponent(H,full^s))continue;
        for(int i=0;i<h;++i)A[i]=H[i]|((s>>i&1)?x:0);
        A[h]=s;
        if(flood(A,x,full|x)!=(full|x))continue;
        if(ff){
            bool bad=false;
            for(int i=0;i<=h&&!bad;++i){
                if(h==13&&pc(A[i])>7){bad=true;break;}
                for(int j=0;j<=h;++j)if(i!=j&&!(A[i]&~(A[j]|(1u<<j)))){
                    bad=true;break;
                }
            }
            if(bad)continue;
        }
        if(resistant(A,h+1))out[count++]=s;
    }
    return count;
}
'''
(work/"extend.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-std=c++17","-shared","-fPIC",str(work/"extend.cpp"),
                "-o",str(work/"extend.so")],check=True)
py = r'''
from pathlib import Path
import ctypes as ct
from collections import defaultdict
import networkx as nx
import numpy as np
from coretest import rows
D=Path(__file__).parent
lib=ct.CDLL(str(D/"extend.so"))
ptr=np.ctypeslib.ndpointer(dtype=np.uint32,ndim=1,flags="C_CONTIGUOUS")
lib.extensions.argtypes=[ptr,ct.c_int,ct.c_int,ptr]
lib.extensions.restype=ct.c_int
def code(g):
    return nx.to_graph6_bytes(g,header=False).decode().strip()
def graph(s):
    return nx.from_graph6_bytes(s.encode())
def key(g):
    d=dict(g.degree())
    return tuple(sorted((d[i],tuple(sorted(d[j] for j in g[i]))) for i in g))
class Registry:
    def __init__(self):
        self.by=defaultdict(list)
        self.list=[]
    def add(self,g):
        t=key(g)
        if any(nx.is_isomorphic(g,h) for h in self.by[t]):return False
        self.by[t].append(g)
        self.list.append(g)
        return True
def read(n):
    f=D/("level%d.g6"%n)
    reg=Registry()
    if f.exists():
        for s in f.read_text().splitlines():reg.add(graph(s))
    return reg
def save(n,reg):
    (D/("level%d.g6"%n)).write_text("".join(code(g)+"\n" for g in reg.list))
def extend(g,ff):
    g=nx.convert_node_labels_to_integers(g,ordering="sorted")
    h=len(g)
    H=np.array([sum(1<<j for j in g[i]) for i in range(h)],np.uint32)
    out=np.empty(1<<h,np.uint32)
    cnt=lib.extensions(H,h,int(ff),out)
    for s in map(int,out[:cnt]):
        a=g.copy()
        a.add_node(h)
        a.add_edges_from((i,h) for i in range(h) if s>>i&1)
        yield a
'''
(work/"recover.py").write_text(py)
sys.path.insert(0,str(work))
from recover import *
import time
start=time.monotonic()
reg=read(10)
reg.add(nx.petersen_graph())
save(10,reg)
for n in range(11,15):
    src=reg
    reg=read(n)
    if n==14:
        reg.add(graph("MHCIIiRhTkXHuczG?"))
    hits=0
    for g in src.list:
        for a in extend(g,n==14):
            hits+=1
            reg.add(a)
    save(n,reg)
    print("order",n,"parents",len(src.list),"labelled resistant extensions",hits,
          "distinct",len(reg.list),"fold-free only" if n==14 else "folds allowed",
          "elapsed",round(time.monotonic()-start,1),flush=True)
```

