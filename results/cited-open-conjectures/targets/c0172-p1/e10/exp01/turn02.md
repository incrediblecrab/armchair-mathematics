```python
import ctypes as ct
import itertools as it
import os, pickle, subprocess, tempfile, time
from pathlib import Path
import networkx as nx
import numpy as np

work = Path(tempfile.mkdtemp(prefix="coupled-stars-"))
print("workspace", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <unordered_set>
#include <vector>
using U=uint64_t;
using namespace std;
static vector<U> out;
static inline int pc(unsigned x){return __builtin_popcount(x);}
static inline int ix(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
static void unpack(int n,U k,int *a){
    fill(a,a+n,0);
    for(int j=1;j<n;j++)for(int i=0;i<j;i++)if((k>>ix(i,j))&1){
        a[i]|=1<<j;a[j]|=1<<i;
    }
}
static U canonrec(int n,const int *a,array<int,12> p,int m){
    while(m<n){
        U sig[12]={};
        for(int i=0;i<n;i++)for(int j=0;j<m;j++)sig[i]=(sig[i]<<4)|pc(a[i]&p[j]);
        array<int,12> q{};int t=0;
        for(int j=0;j<m;j++){
            int vs[12],k=0;
            for(int s=p[j];s;s&=s-1)vs[k++]=__builtin_ctz(s);
            sort(vs,vs+k,[&](int x,int y){return sig[x]<sig[y];});
            for(int i=0;i<k;i++){
                if(i==0||sig[vs[i]]!=sig[vs[i-1]])++t;
                q[t-1]|=1<<vs[i];
            }
        }
        if(t==m)break;
        p=q;m=t;
    }
    if(m==n){
        U k=0;
        for(int j=1;j<n;j++){
            int r=a[__builtin_ctz(p[j])];
            for(int i=0;i<j;i++)if(r&p[i])k|=U(1)<<ix(i,j);
        }
        return k;
    }
    int t=-1;
    for(int j=0;j<m;j++)if(pc(p[j])>1&&(t<0||pc(p[j])<pc(p[t])))t=j;
    U best=~U(0);int done=0;
    for(int s=p[t];s;s&=s-1){
        int v=__builtin_ctz(s);bool twin=false;
        for(int h=done;h;h&=h-1){
            int w=__builtin_ctz(h);
            if(!((a[v]^a[w])&~((1<<v)|(1<<w)))){twin=true;break;}
        }
        if(twin)continue;
        done|=1<<v;
        auto q=p;
        for(int j=m;j>t+1;j--)q[j]=q[j-1];
        q[t]=1<<v;q[t+1]=p[t]^q[t];
        best=min(best,canonrec(n,a,q,m+1));
    }
    return best;
}
static U canon(int n,const int*a){
    array<int,12> p{};p[0]=(1<<n)-1;return canonrec(n,a,p,1);
}
extern "C" U canonical(int n,U k){int a[12];unpack(n,k,a);return canon(n,a);}
static bool conn(int allowed,const int*a){
    int seen=0,front=allowed&-allowed;
    while(front){seen|=front;int nb=0;
        for(int h=front;h;h&=h-1)nb|=a[__builtin_ctz(h)];
        front=nb&allowed&~seen;
    }
    return seen==allowed;
}
extern "C" size_t down(int n,const U*parents,size_t count){
    unordered_set<U> keys,raw;
    for(size_t h=0;h<count;h++){
        U k=parents[h];int a[12];unpack(n,k,a);
        for(int j=1;j<n;j++)for(int s=a[j]&((1<<j)-1);s;s&=s-1){
            int i=__builtin_ctz(s);
            if(pc(a[i])==1||pc(a[j])==1)continue;
            U x=k^(U(1)<<ix(i,j));if(!raw.insert(x).second)continue;
            a[i]^=1<<j;a[j]^=1<<i;
            if(conn((1<<n)-1,a))keys.insert(canon(n,a));
            a[i]^=1<<j;a[j]^=1<<i;
        }
    }
    out.assign(keys.begin(),keys.end());sort(out.begin(),out.end());return out.size();
}
extern "C" size_t extend(int n,const U*parents,size_t count,const U*good,int blocks,U*stats){
    unordered_set<U> hits;
    int m=n-1,lim=1<<m,stride=1<<n;
    for(size_t h=0;h<count;h++){
        int a[12],degree[12],noncut=0;unpack(m,parents[h],a);
        for(int i=0;i<m;i++){
            degree[i]=pc(a[i]);if(conn((lim-1)^(1<<i),a))noncut|=1<<i;
        }
        int small[13]={},equal[13]={};
        for(int d=2;d<=m;d++)for(int i=0;i<m;i++)if(noncut&(1<<i)){
            if(degree[i]+1<d)small[d]|=1<<i;
            if(degree[i]+1==d)equal[d]|=1<<i;
        }
        for(int s=1;s<lim;s++){
            int d=pc(s);
            if(d>=2&&(small[d]||(equal[d]&~s)))continue;
            ++stats[0];
            int stars[12],ns=0,nh=0;
            if(d>=2&&d<=5){stars[ns++]=s;nh+=d>=4;}
            for(int i=0;i<m;i++){
                int b=(s>>i)&1,k=degree[i]+b;
                if(k>=2&&k<=5){stars[ns++]=a[i]|(b<<m);nh+=k>=4;}
            }
            if(nh<2)continue;
            ++stats[1];
            bool sat=false;
            for(int b=0;b<blocks;b++){
                const U*g=good+(size_t)b*stride;U z=~U(0);
                for(int i=0;i<ns&&z;i++)z&=g[stars[i]];
                if(z){sat=true;break;}
            }
            if(!sat){
                ++stats[2];
                int x[12];for(int i=0;i<m;i++)x[i]=a[i]|(((s>>i)&1)<<m);
                x[m]=s;hits.insert(canon(n,x));
            }
        }
    }
    out.assign(hits.begin(),hits.end());sort(out.begin(),out.end());return out.size();
}
extern "C" void result(U*dst){copy(out.begin(),out.end(),dst);}
'''
(work/"compute.cpp").write_text(src)
cmd = ["c++","-std=c++17","-O3","-shared","-fPIC",str(work/"compute.cpp"),"-o",str(work/"libcompute.so")]
subprocess.run(cmd, check=True)
support = r'''
import ctypes as ct, itertools as it, numpy as np, networkx as nx
from pathlib import Path
lib=ct.CDLL(str(Path(__file__).with_name("libcompute.so")))
ptr=np.ctypeslib.ndpointer(np.uint64,flags="C_CONTIGUOUS")
lib.canonical.argtypes=[ct.c_int,ct.c_uint64];lib.canonical.restype=ct.c_uint64
lib.down.argtypes=[ct.c_int,ptr,ct.c_size_t];lib.down.restype=ct.c_size_t
lib.extend.argtypes=[ct.c_int,ptr,ct.c_size_t,ptr,ct.c_int,ptr];lib.extend.restype=ct.c_size_t
lib.result.argtypes=[ptr];lib.result.restype=None
def result(k):
    x=np.empty(k,dtype=np.uint64);lib.result(x);return x
def bit(i,j):
    if i>j:i,j=j,i
    return 1<<(j*(j-1)//2+i)
def graph(n,key):
    key=int(key);g=nx.empty_graph(n)
    g.add_edges_from((i,j) for j in range(1,n) for i in range(j) if key&bit(i,j))
    return g
def maximal(n):
    k=bit(0,1)|bit(0,2)|bit(1,2)
    for i in range(3,n):k|=bit(0,i)|bit(1,i)|bit(i-1,i)
    first=lib.canonical(n,k);seen={first};q=[first]
    while q:
        k=q.pop();g=graph(n,k);ok,e=nx.check_planarity(g);assert ok
        for u,v in g.edges():
            a=e.next_face_half_edge(u,v)[1];b=e.next_face_half_edge(v,u)[1]
            if not g.has_edge(a,b):
                h=lib.canonical(n,k^bit(u,v)^bit(a,b))
                if h not in seen:seen.add(h);q.append(h)
    return np.array(sorted(seen),dtype=np.uint64)
def bank(n):
    x=maximal(n);layers=[x]
    while len(x):
        x=result(lib.down(n,x,len(x)))
        if len(x):layers.append(x)
    return np.concatenate(layers)
def tables(n):
    rows=np.zeros((1,1),dtype=np.uint8)
    for j in range(1,n):
        top=rows.max(axis=1)
        rows=np.concatenate([np.column_stack((p,np.full(len(p),v,dtype=np.uint8)))
                             for v in range(4) if len(p:=rows[top+1>=v])])
    np.random.default_rng(1404).shuffle(rows,axis=0)
    bits=np.uint8(1)<<rows;pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
    B=(len(rows)+63)//64
    tab=np.zeros((1<<n,B),dtype="<u8")
    buf=np.zeros(8*B,dtype=np.uint8)
    for d in range(2,6):
        for S in it.combinations(range(n),d):
            v=pop[np.bitwise_or.reduce(bits[:,S],axis=1)]>=min(3,d)
            x=np.packbits(v,bitorder="little");buf[:len(x)]=x
            tab[sum(1<<j for j in S)]=buf.view("<u8")
    return np.ascontiguousarray(tab.T),len(rows)
'''
(work/"support.py").write_text(support)
import sys
sys.path.insert(0,str(work))
import support as s
start=time.monotonic()
p=s.bank(9)
assert len(p)==71885
np.save(work/"bank9.npy",p)
print("order9 bank",len(p),"seconds",round(time.monotonic()-start,1),flush=True)
tab,nrows=s.tables(10)
stats=np.zeros(3,dtype=np.uint64)
keys=s.result(s.lib.extend(10,p,len(p),tab,len(tab),stats))
planar=[int(k) for k in keys if nx.check_planarity(s.graph(10,k))[0]]
np.save(work/"hits10.npy",np.array(planar,dtype=np.uint64))
print("order10 normalized maps",nrows,"presentations/eligible/full-unsat",stats.tolist(),
      "distinct full-unsat before/after planarity",len(keys),len(planar),
      "seconds",round(time.monotonic()-start,1),flush=True)
print("order10 planar survivor keys (bit ij at j*(j-1)//2+i for i<j)",planar,flush=True)
```
