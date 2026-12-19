```python
import ctypes
import hashlib
import itertools
import os
import random
import subprocess
import tempfile
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose3, Minisat22

# Generate rooted graphs directly in breadth-first order, without suppressing
# the root. Reject a prefix only if another BFS ordering already beats it
# using completely known rows. On a completed graph this is a canonical test.
src = r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <unordered_set>
#include <string>
using namespace std;
using U=uint32_t; using W=uint64_t;
inline int pc(U x){return __builtin_popcount(x);}
inline int lo(U x){return __builtin_ctz(x);}
inline int lw(W x){return __builtin_ctzll(x);}
inline U bit(int i){return U(1)<<i;}
inline W eb(int i){return W(1)<<i;}
int n;
U A[26];
int ord[26], lab[26];
bool better(int i,int p,int m,U seen){
    if(i==p || i==m || ord[i]>=p) return false;
    U a=A[ord[i]], s=0, x=a&seen, y=a&~seen;
    for(;x;x&=x-1) s|=bit(lab[lo(x)]);
    int h=pc(y);
    s|=((bit(h)-1)<<m);
    U diff=s^A[i];
    if(diff) return (s&(diff&-diff))!=0;
    int j=m;
    for(x=y;x;x&=x-1){int v=lo(x);lab[v]=j;ord[j++]=v;}
    if(better(i+1,p,j,seen|y)) return true;
    if(h==2){
        swap(ord[m],ord[m+1]);
        lab[ord[m]]=m;lab[ord[m+1]]=m+1;
        if(better(i+1,p,j,seen|y)) return true;
    }
    return false;
}
bool canonical(int p){ord[0]=lab[0]=0;return !better(0,p,1,1);}

int mE, eu[40],ev[40],stub;
W near1[40],near2[40],inc[26];
int col[40], allowed[40],steps;
bool cutoff;
bool color(W todo,int used){
    if(!todo) return true;
    if(++steps>2500){cutoff=true;return false;}
    int k=-1,best=7,score=-1;
    for(W x=todo;x;x&=x-1){
        int j=lw(x), d=pc(allowed[j]);
        if(d>best) continue;
        int s=__builtin_popcountll(near2[j]&todo);
        if(d<best || s>score){best=d;score=s;k=j;}
    }
    U options=allowed[k]; int unused=(~used)&3;
    if(unused) options&=~(unused&(unused-1));
    unused=(~used)&60;
    if(unused) options&=~(unused&(unused-1));
    todo^=eb(k);
    for(;options;options&=options-1){
        int c=lo(options); U b=bit(c);
        W affected=(c<2?near1[k]:near2[k])&todo, changed=0;
        bool ok=true;
        for(W x=affected;x;x&=x-1){
            int j=lw(x);
            if(allowed[j]&b){
                changed|=eb(j); allowed[j]^=b;
                if(!allowed[j]){ok=false;break;}
            }
        }
        col[k]=c;
        if(ok && color(todo,used|b)) return true;
        for(W x=changed;x;x&=x-1) allowed[lw(x)]|=b;
        if(cutoff) return false;
    }
    return false;
}
void demand(bool t){if(!t){puts("INTERNAL CHECK FAILED");fflush(stdout);abort();}}
typedef int (*Fallback)(int,const int*,const int*,int,int,int*);
typedef void (*Example)(int,const int*,const int*,int,int,const int*);
Fallback fallback; Example example;
long long N,yes,skips,hard,types[4],nodes;
uint64_t digest;
unordered_set<string> prior[24];
string id(){
    string s;
    for(int i=0;i<n;++i) for(U x=A[i]&~(bit(i+1)-1);x;x&=x-1)
        s.push_back(char(lo(x)));
    // Include row boundaries: two different degree sequences of forward
    // neighbors must not be identified by their concatenation alone.
    for(int i=0;i<n;++i) s.push_back(char(pc(A[i]&~(bit(i+1)-1))));
    return s;
}
int tick; bool stopit,only_count,add_prior;
chrono::steady_clock::time_point deadline;
void hit(){
    if(add_prior){prior[n].insert(id());return;}
    ++N;
    if(only_count) return;
    if(prior[n].count(id())){++skips;return;}
    memset(inc,0,sizeof inc);mE=0;
    auto edge=[](int a,int b){
        int j=mE++;eu[j]=a;ev[j]=b;inc[a]|=eb(j);inc[b]|=eb(j);
    };
    for(int i=0;i<n;++i){
        for(U x=A[i]&~(bit(i+1)-1);x;x&=x-1) edge(i,lo(x));
        if(!i){stub=mE;edge(0,n);}
    }
    for(int j=0;j<mE;++j)
        near1[j]=(inc[eu[j]]|inc[ev[j]])&~eb(j);
    for(int j=0;j<mE;++j){
        W s=near1[j];
        for(W x=s;x;x&=x-1) s|=near1[lw(x)];
        near2[j]=s&~eb(j); allowed[j]=63;
    }
    for(W x=near2[stub];x;x&=x-1) allowed[lw(x)]^=4;
    col[stub]=2;steps=0;cutoff=false;
    if(!color(((eb(mE)-1)^eb(stub)),4)){
        ++hard;
        if(!fallback(n,eu,ev,mE,stub,col)){stopit=true;return;}
    }
    demand(col[stub]==2);
    // Independent check in the stubbed graph: a matching, and for a
    // strong color its endpoints must induce precisely its own edges.
    for(int c=0;c<6;++c){
        U V=0;
        for(int j=0;j<mE;++j) if(col[j]==c){
            U e=bit(eu[j])|bit(ev[j]);demand(!(e&V)); V|=e;
        }
        if(c>=2) for(int j=0;j<mE;++j)
            if((V&bit(eu[j]))&&(V&bit(ev[j]))) demand(col[j]==c);
    }
    ++yes;
    int dfn[26]{},low[26]{},timer=0;bool bridge=false;
    auto dfs=[&](auto&& self,int v,int p)->void{
        low[v]=dfn[v]=++timer;
        for(U x=A[v];x;x&=x-1){
            int w=lo(x);if(w==p) continue;
            if(dfn[w]) low[v]=min(low[v],dfn[w]);
            else {self(self,w,v);low[v]=min(low[v],low[w]);
                  if(low[w]>dfn[v]) bridge=true;}
        }
    };
    dfs(dfs,0,-1);
    int tri=(A[lo(A[0])]&A[0])!=0;
    ++types[2*tri+int(bridge)];
    if(yes==1) example(n,eu,ev,mE,stub,col);
    for(int j=0;j<mE;++j)
        digest=(digest ^ uint64_t(6*(26*eu[j]+ev[j])+col[j]))*1099511628211ULL;
}
inline void toggle(int i,int j){A[i]^=bit(j);A[j]^=bit(i);}
void gen(int i,int m){
    if(stopit) return;
    if((++tick&8191)==0 && chrono::steady_clock::now()>deadline){stopit=true;return;}
    if(i==m){if(m==n) hit();return;}
    int d=(i?3:2)-pc(A[i]);
    demand(d>=0&&d<=2);
    U pool=0;
    for(int j=i+1;j<m;++j) if(pc(A[j])<3) pool|=bit(j);
    auto step=[&](U old,int fresh){
        if(m+fresh>n) return;
        U add=old|((bit(fresh)-1)<<m);
        for(U x=add;x;x&=x-1) toggle(i,lo(x));
        if(canonical(i+1)) gen(i+1,m+fresh);
        for(U x=add;x;x&=x-1) toggle(i,lo(x));
    };
    step(0,d);
    if(d) for(U x=pool;x&&!stopit;x&=x-1){
        U a=x&-x;step(a,d-1);
        if(d==2) for(U y=x^a;y&&!stopit;y&=y-1) step(a|(y&-y),0);
    }
}
// Obtain the same canonical BFS representation for the previously sampled
// lobes, minimizing over every allowed ordering at a new sibling pair.
U P[26],bestrows[26],rows[26]; bool have;
void priorvisit(int i,int m,U seen){
    if(i==n){
        for(int j=0;j<n;++j){
            U dif=rows[j]^bestrows[j];
            if(have&&dif&&!(rows[j]&(dif&-dif))) return;
            if(dif) break;
        }
        memcpy(bestrows,rows,n*sizeof(U));have=true;return;
    }
    U a=P[ord[i]],y=a&~seen,s=0;
    for(U x=a&seen;x;x&=x-1)s|=bit(lab[lo(x)]);
    int h=pc(y),j=m;
    rows[i]=s|((bit(h)-1)<<m);
    for(U x=y;x;x&=x-1){int v=lo(x);lab[v]=j;ord[j++]=v;}
    priorvisit(i+1,j,seen|y);
    if(h==2){swap(ord[m],ord[m+1]);lab[ord[m]]=m;lab[ord[m+1]]=m+1;
             priorvisit(i+1,j,seen|y);}
}
extern "C" void remember(int nn,const U* p,int r){
    n=nn;memcpy(P,p,n*sizeof(U));have=false;ord[0]=r;lab[r]=0;
    priorvisit(0,1,bit(r));memcpy(A,bestrows,n*sizeof(U));prior[n].insert(id());
}
extern "C" int run(int nn,int seconds,int count,Fallback f,Example ex){
    n=nn;only_count=count;fallback=f;example=ex;
    deadline=chrono::steady_clock::now()+chrono::milliseconds(seconds);
    stopit=false;add_prior=false;N=yes=skips=hard=nodes=tick=0;
    digest=14695981039346656037ULL;memset(types,0,sizeof types);memset(A,0,sizeof A);
    gen(0,1);
    printf("%s n=%d classes=%lld previous=%lld checked=%lld fallback=%lld "
           "profiles[plain,bridge,triangle,both]=%lld,%lld,%lld,%lld "
           "witness-FNV64=%016llx\n",stopit?"PARTIAL":"COMPLETE",n,N,skips,yes,
           hard,types[0],types[1],types[2],types[3],(unsigned long long)digest);
    fflush(stdout);demand(only_count||stopit||N==skips+yes);
    return stopit?-1:int(N);
}
"""
work = tempfile.mkdtemp(prefix="strongstub_bfs_")
cpp = os.path.join(work, "bfs.cpp")
lib = os.path.join(work, "bfs.so")
with open(cpp, "x") as f:
    f.write(src)
subprocess.run(["g++", "-O3", "-std=c++17", "-shared", "-fPIC", cpp, "-o", lib],
               check=True)
print("generator", hashlib.sha256(src.encode()).hexdigest(), "workspace", work, flush=True)
api = ctypes.CDLL(lib)
I = ctypes.c_int
IP = ctypes.POINTER(I)
U = ctypes.c_uint32
F = ctypes.CFUNCTYPE(I,I,IP,IP,I,I,IP)
X = ctypes.CFUNCTYPE(None,I,IP,IP,I,I,IP)
api.run.argtypes = [I,I,I,F,X]
api.remember.argtypes = [I,ctypes.POINTER(U),I]
failed = []

def cnf(edges, fix=None):
    G = nx.Graph()
    G.add_edges_from(edges)
    L = nx.line_graph(G)
    ix = {tuple(sorted(e)): j for j,e in enumerate(edges)}
    cl = []
    for e in L:
        j = ix[tuple(sorted(e))]
        row = list(range(6*j+1, 6*j+7))
        cl.append(row)
        cl.extend([-a,-b] for a,b in itertools.combinations(row,2))
        for g,d in nx.single_source_shortest_path_length(L,e,cutoff=2).items():
            k = ix[tuple(sorted(g))]
            if k>j:
                cl.extend([-row[c],-(6*k+1+c)] for c in range(0 if d==1 else 2,6))
    if fix is not None:
        cl.append([6*fix+3])
    return cl

@F
def fallback(n,a,b,m,stub,out):
    try:
        H = list(zip(a[:m],b[:m]))
        with Glucose3(bootstrap_with=cnf(H,stub)) as s:
            if s.solve():
                pos = set(s.get_model())
                for j in range(m):
                    out[j] = next(c for c in range(6) if 6*j+1+c in pos)
                return 1
        B = H[:stub]+H[stub+1:]
        hub = [(k*n+u,k*n+v) for k in range(3) for u,v in B] + [(k*n,3*n) for k in range(3)]
        cl = cnf(hub)
        print("FAILED root=0, lobe order",n,"edges",B,flush=True)
        with Glucose3(bootstrap_with=cl,with_proof=True) as s:
            assert not s.solve()
            proof = s.get_proof() or []
        steps = 0
        with Minisat22(bootstrap_with=cl) as v:
            for line in proof+["0"]:
                if line.startswith("d"):
                    continue
                q = list(map(int,line.split()))
                assert q.pop()==0
                ok,_ = v.propagate(assumptions=[-x for x in q])
                assert not ok
                v.add_clause(q)
                steps += 1
        print("unrestricted hub independently RUP-checked",len(hub),len(cl),steps,flush=True)
        failed.append("verified hub")
    except BaseException as e:
        failed.append(repr(e))
        print("fallback error",repr(e),flush=True)
    return 0

@X
def example(n,a,b,m,stub,col):
    print("first new witness",n,"edge endpoints",
          list(zip(a[:m],b[:m])),"colors","".join(map(str,col[:m])),flush=True)

rng = random.Random(261122254)
def norm(E):
    return tuple(sorted((min(a,b),max(a,b)) for a,b in E))
def raw(n):
    stubs = [v for v in range(n) for _ in range(2 if v==0 else 3)]
    while True:
        rng.shuffle(stubs)
        E = norm(zip(stubs[::2],stubs[1::2]))
        if any(a==b for a,b in E) or len(set(E))!=len(E):
            continue
        if nx.is_connected(nx.Graph(E)):
            return E
def remember_sample(n):
    for mode in range(4):
        for _ in range(48):
            if mode==0:
                E=raw(n)
            elif mode==1:
                E=raw(n-2)
                a,b=[v for u,v in E if u==0]
                x,y=n-2,n-1
                E=norm([e for e in E if 0 not in e]+[(0,x),(0,y),(x,y),(a,x),(b,y)])
            elif mode==2:
                z,x,y,r=range(n-4,n)
                E=norm(list(raw(n-4))+[(0,z),(z,x),(z,y),(x,y),(r,x),(r,y)])
            else:
                i=rng.choice(list(range(5,n-5,2)))
                j=n-1-i
                E=norm(list(raw(i))+[(i+a,i+b) for a,b in raw(j)]+[(0,i)])
                e=rng.choice(E)
                E=norm([g for g in E if g!=e]+[(e[0],n-1),(e[1],n-1)])
            rows=[0]*n
            for u,v in E:
                rows[u]|=1<<v
                rows[v]|=1<<u
            r=next(i for i,s in enumerate(rows) if s.bit_count()==2)
            api.remember(n,(U*n)(*rows),r)

start=time.monotonic()
for n in range(15,24,2):
    remember_sample(n)
for n,known in [(5,1),(7,4),(9,19),(11,114),(13,839),(15,7618)]:
    got=api.run(n,20000,1,fallback,example)
    assert got==known,(n,got,known)
for n in range(17,24,2):
    ms=int(1000*(255-(time.monotonic()-start)))
    if ms<=0:
        break
    got=api.run(n,ms,0,fallback,example)
    print("elapsed",round(time.monotonic()-start,2),flush=True)
    if failed or got<0:
        break
```
