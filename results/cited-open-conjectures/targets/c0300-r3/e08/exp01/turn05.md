```python
import ctypes as C
import itertools as it
import time, tempfile, subprocess, pathlib, base64, zlib, json
from collections import Counter
from functools import lru_cache
import networkx as nx

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <unordered_map>
#include <vector>
#if __has_include(<boost/graph/boyer_myrvold_planar_test.hpp>)
#define BOOST_PLAN 1
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#else
#define BOOST_PLAN 0
#endif
using U=uint32_t; using V=uint64_t; using A=std::array<U,32>;
static int pc(U x){return __builtin_popcount(x);}
static int ix(U x){return __builtin_ctz(x);}
static U one(int j){return U(1)<<j;}
static U full(int n){return n==32?~U(0):(one(n)-1);}
static U mix(U x){
    x^=x>>16; x*=0x7feb352dU; x^=x>>15; x*=0x846ca68bU; return x^(x>>16);
}
using Check=int(*)(int,const U*);
static Check pyplan=nullptr;
extern "C" int init(Check cb){pyplan=cb;return BOOST_PLAN;}
static bool planar(int n,const A&a){
#if BOOST_PLAN
    using G=boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS>;
    G g(n);
    for(int u=0;u<n;u++)for(U s=a[u]&~(one(u)-1);s;s&=s-1)
        boost::add_edge(u,ix(s),g);
    return boost::boyer_myrvold_planarity_test(g);
#else
    return pyplan(n,a.data());
#endif
}
struct G{A a,col;};
static bool match(U left,const A& a,const A& b,const A& can){
    if(!left)return true;
    int opt=33,v=-1;
    for(U t=left;t;t&=t-1){
        int i=ix(t),c=pc(can[i]); if(!c)return false;
        if(c<opt){opt=c;v=i;if(c==1)break;}
    }
    left^=one(v);
    for(U t=can[v];t;t&=t-1){
        int w=ix(t); A nx;
        bool good=true;
        for(U z=left;z;z&=z-1){
            int i=ix(z);
            nx[i]=can[i]&~one(w)&((a[v]&one(i))?b[w]:~b[w]);
            if(!nx[i]){good=false;break;}
        }
        if(good&&match(left,a,b,nx))return true;
    }
    return false;
}
struct Store{
    int n,k;
    std::vector<G> gs;
    std::unordered_map<V,std::vector<int>> bins;
    Store(int n,int k):n(n),k(k){}
    void insert(const A&a,int d){
        A c{},e{};
        U rivals=0;
        for(int i=0;i<n;i++){c[i]=pc(a[i]);if(c[i]==U(d))rivals|=one(i);}
        for(int r=0;r<4;r++){
            for(int i=0;i<n;i++){
                U h=0;
                for(U t=a[i];t;t&=t-1)h+=r==0?one(4*c[ix(t)]):mix(c[ix(t)]);
                e[i]=r==0?h:mix(c[i]+13*h);
            }
            U tied=0;
            for(U t=rivals;t;t&=t-1){
                int i=ix(t);
                if(e[i]<e[n-1])return;
                if(e[i]==e[n-1])tied|=one(i);
            }
            rivals=tied;c.swap(e);
        }
        U h1=0,h2=0;
        for(int i=0;i<n;i++){h1+=mix(c[i]);h2+=mix(c[i]^0xe346145bU);}
        V key=(V(h1)<<32)|h2;
        auto at=bins.find(key);
        if(at!=bins.end())for(int pos:at->second){
            const auto &g=gs[pos];A can{};bool ok=true;
            for(int i=0;i<n;i++){
                for(int j=0;j<n;j++)if(c[i]==g.col[j])can[i]|=one(j);
                if(!can[i]){ok=false;break;}
            }
            if(ok&&match(full(n),a,g.a,can))return;
        }
        if(!planar(n,a))return;
        bins[key].push_back(gs.size()); gs.push_back(G{a,c});
    }
};
extern "C" Store* make_store(int n,int k){return new Store(n,k);}
extern "C" void drop(Store*s){delete s;}
extern "C" int count(Store*s){return s->gs.size();}
extern "C" void dump(Store*s,U*out){
    for(auto &g:s->gs){std::memcpy(out,g.a.data(),s->n*sizeof(U));out+=s->n;}
}
static constexpr U NO=~U(0);
static U witness(const A&a,U s,int k){
    if(k<=0)return 0;
    if(pc(s)<k)return NO;
    int best=4,v=-1;
    for(U t=s;t;t&=t-1){
        int i=ix(t),d=pc(s&a[i]);
        if(d<best){best=d;v=i;if(d<=1)break;}
    }
    U b=one(v),N=a[v]&s,t=s^b;
    U z=witness(a,t&~N,k-1);
    if(z!=NO)return z|b;
    if(best<=1)return NO;
    if(best==2){
        int x=ix(N),y=ix(N&(N-1));if(a[x]&one(y))return NO;
        z=witness(a,t&~(N|a[x]|a[y]),k-2);
        return z==NO?NO:z|N;
    }
    return witness(a,t,k);
}
extern "C" void feed(Store* st,int d,int kr,const U*rows,const U*blocks,int nb){
    int n=st->n,k=st->k,m=n-d-1;
    U P=0,need=0,twice=0,cap1=0; A a{};
    for(int i=0;i<m;i++){
        a[i]=rows[i];int g=pc(a[i]);U b=one(i);
        if(g<3)P|=b;
        if(g<d)need|=b;
        if(g+1<d)twice|=b;
        if(g==2)cap1|=b;
    }
    if(pc(need)+pc(twice)>2*d)return;
    std::vector<U> opts,cover;
    if(d==1)opts.push_back(0);
    for(U t=P;t;t&=t-1){
        U b=t&-t;opts.push_back(b);
        for(U z=(t^b)&~a[ix(b)];z;z&=z-1)opts.push_back(b|(z&-z));
    }
    if(d==2)cover.push_back(witness(a,full(m),kr));
    for(unsigned i=0;i<opts.size();i++){
        U L=opts[i];
        if((twice&~L)||pc(need&~L)>2*(d-1))continue;
        unsigned stop=d==1?i+1:opts.size();
        for(unsigned j=i;j<stop;j++){
            U R=d==1?0:opts[j],both=L&R,un=L|R;
            if((both&cap1)||(need&~un)||(twice&~both))continue;
            bool hit=true;
            for(int c=0;c<nb;c++)if(!(blocks[c]&un)){hit=false;break;}
            if(!hit)continue;
            if(d==2){
                bool avoid=false;
                for(U z:cover)if(!(z&un)){avoid=true;break;}
                if(!avoid){
                    U z=witness(a,full(m)&~un,kr);
                    if(z!=NO){cover.push_back(z);avoid=true;}
                }
                if(1+kr+int(avoid)!=k)continue;
            }
            A b=a;
            b[m]=L|one(n-1);
            for(U t=L;t;t&=t-1)b[ix(t)]|=one(m);
            if(d==2){
                b[m+1]=R|one(n-1);
                for(U t=R;t;t&=t-1)b[ix(t)]|=one(m+1);
            }
            b[n-1]=(d==2?3U:1U)<<m;
            st->insert(b,d);
        }
    }
}
'''
start=time.monotonic()
class Budget(Exception): pass
U=C.c_uint32
UP=C.POINTER(U)
CB=C.CFUNCTYPE(C.c_int,C.c_int,UP)
def graph(a):
    g=nx.empty_graph(len(a))
    for i,mask in enumerate(a):
        s=mask&~((1<<(i+1))-1)
        while s:
            b=s&-s;g.add_edge(i,b.bit_length()-1);s-=b
    return g
@CB
def plan(n,a):
    return int(nx.check_planarity(graph(tuple(a[:n])))[0])
def code(a):
    return nx.to_graph6_bytes(graph(a),header=False).strip().decode()
def snap(data):
    return base64.b85encode(zlib.compress(json.dumps(data).encode(),9)).decode()
def lo(n):return (3*n+7)//8
@lru_cache(None)
def parts(m,k,cap,first=1):
    if not m:return ((),) if not k else ()
    if cap==0 or k<lo(m) or k>m:return ()
    out=[]
    for h in range(first,m+1):
        for l in range(lo(h),min(h,k-lo(m-h))+1):
            for rest in parts(m-h,k-l,cap-1,h):
                if not rest or (h,l)<=rest[0]:out.append(((h,l),)+rest)
    return tuple(out)
def assemblies(types):
    if len(types)==1:
        h,l=types[0]
        for a in gen(h,l):yield a,((1<<h)-1,)
        return
    lists=[]
    for key,grp in it.groupby(types):
        count=len(list(grp));gs=gen(*key)
        if not gs:return
        lists.append(it.combinations_with_replacement(gs,count))
    for combo in it.product(*lists):
        a=[];blocks=[]
        for group in combo:
            for b in group:
                L=len(a);blocks.append(((1<<len(b))-1)<<L)
                a.extend(s<<L for s in b)
        yield tuple(a),blocks
cat={}
with tempfile.TemporaryDirectory() as td:
    path=pathlib.Path(td)
    (path/"cores.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(path/"cores.cpp"),"-o",str(path/"cores.so")],check=True)
    lib=C.CDLL(str(path/"cores.so")); P=C.c_void_p
    for name,args,ret in [("init",[CB],C.c_int),("make_store",[C.c_int,C.c_int],P),
        ("drop",[P],None),("count",[P],C.c_int),("dump",[P,UP],None),
        ("feed",[P,C.c_int,C.c_int,UP,UP,C.c_int],None)]:
        fun=getattr(lib,name);fun.argtypes=args;fun.restype=ret
    print("native planarity",lib.init(plan),flush=True)
    @lru_cache(None)
    def gen(n,k):
        if n==1:return ((0,),) if k==1 else ()
        if n<1 or k<lo(n) or k>n:return ()
        s=lib.make_store(n,k)
        try:
            for d in (1,2):
                m=n-d-1
                if m<0:continue
                for kr in range(max(0,k-d,lo(m)),k):
                    for types in parts(m,kr,2*d):
                        for a,blocks in assemblies(types):
                            if time.monotonic()-start>272:
                                print("interrupted",n,k,"currently",lib.count(s),"root types",types,flush=True)
                                raise Budget
                            lib.feed(s,d,kr,(U*m)(*a),(U*len(blocks))(*blocks),len(blocks))
            size=lib.count(s); buf=(U*(size*n))();lib.dump(s,buf)
            if size>1000 or n>=24:
                print("complete",n,k,size,"sec",round(time.monotonic()-start,1),flush=True)
            return tuple(tuple(buf[i*n:(i+1)*n]) for i in range(size))
        finally:lib.drop(s)
    try:
        for n in (8,16,24,32):
            gs=list(gen(n,3*n//8))
            if n>8:
                h=n//2
                g=nx.empty_graph(n)
                for i in range(h):g.add_edges_from(((i,(i+1)%h),(i,h+i),(h+i,h+(i+2)%h)))
                gs.append(tuple(sum(1<<j for j in g[i]) for i in range(n)))
            cat[n]=[code(a) for a in gs]
            print("ORDER",n,"total",len(gs),"by edges",dict(sorted(Counter(sum(map(int.bit_count,a))//2 for a in gs).items())),
                  "CAT",snap(cat),flush=True)
    except Budget:
        print("budget reached",flush=True)
```
