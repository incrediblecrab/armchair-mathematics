```python
# Enumerate the subdivision hosts directly, without needing a planar-map
# generator. Suppression recovers their unique cubic multigraph kernels.
# Deleting a minimum-degree vertex x and its d independent neighbors leaves
# components of total alpha <= k-1. Every component has an attachment port.
import itertools
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="tight24-", dir=".")).resolve()
print("checkpoint directory:", work, flush=True)

native = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#if __has_include(<boost/graph/boyer_myrvold_planar_test.hpp>)
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#define HAVE_PLANAR 1
#else
#define HAVE_PLANAR 0
#endif
using namespace std;
using U = uint32_t;
using Rows = array<U,24>;
using Colors = array<int,24>;
static int pc(U x){return __builtin_popcount(x);}
static int ix(U x){return __builtin_ctz(x);}
using Sink = void(*)(const U*);
struct Job {
    int n,k;
    Sink sink;
    unordered_set<string> seen;
    Job(int n_,int k_,Sink s): n(n_),k(k_),sink(s){}
    string canon(const Rows &g, Colors c, int m){
        array<pair<U,int>,24> sig;
        for(;;){
            for(int i=0;i<n;i++){
                array<int,3> t{}; int j=0;
                for(U q=g[i];q;q&=q-1)t[j++]=c[ix(q)]+1;
                sort(t.begin(),t.end());
                sig[i]={U((((c[i]*32+t[0])*32+t[1])*32+t[2])),i};
            }
            sort(sig.begin(),sig.begin()+n);
            int h=0;
            for(int i=0;i<n;i++){
                if(i && sig[i].first!=sig[i-1].first)++h;
                c[sig[i].second]=h;
            }
            if(h+1==m)break;
            m=h+1;
        }
        if(m==n){
            string s(3*n,0);
            for(int i=0;i<n;i++){
                int j=3*c[i];
                for(U q=g[i];q;q&=q-1)s[j++]=char(1+c[ix(q)]);
                sort(s.begin()+3*c[i],s.begin()+j);
            }
            return s;
        }
        Colors cnt{}; for(int i=0;i<n;i++)cnt[c[i]]++;
        int cell=-1;
        for(int i=0;i<m;i++)if(cnt[i]>1 && (cell<0||cnt[i]<cnt[cell]))cell=i;
        string best;
        for(int i=0;i<n;i++)if(c[i]==cell){
            bool twin=false;
            for(int j=0;j<i;j++)if(c[j]==cell && ((g[i]^g[j]) & ~((1u<<i)|(1u<<j)))==0){twin=true;break;}
            if(twin)continue;
            Colors cc=c; cc[i]=m;
            string z=canon(g,cc,m+1);
            if(best.empty()||z<best)best=z;
        }
        return best;
    }
    void emit(const Rows &g){
        if(!seen.insert(canon(g,Colors{},1)).second)return;
#if HAVE_PLANAR
        boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS> b(n);
        for(int i=0;i<n;i++)for(U q=g[i] & ~((2u<<i)-1);q;q&=q-1)
            boost::add_edge(i,ix(q),b);
        if(!boost::boyer_myrvold_planarity_test(b))return;
#endif
        sink(g.data());
    }
};
struct Extend {
    Job &job;
    int r,d,ar;
    U full,cap1=0,cap2=0,cap3=0;
    Rows g{};
    vector<U> choices;
    array<U,8> unions{};
    array<U,3> chosen{};
    unordered_map<U,int> mem;
    Extend(Job &j,int d_,int ar_,const U *a):job(j),r(j.n-d_-1),d(d_),ar(ar_),full((1u<<r)-1){
        copy(a,a+r,g.begin());
        for(int v=0;v<r;v++){
            int cap=3-pc(g[v]); U b=1u<<v;
            if(cap>=1)cap1|=b;
            if(cap>=2)cap2|=b;
            if(cap>=3)cap3|=b;
        }
    }
    int alpha(U p){
        if(!p)return 0;
        auto it=mem.find(p); if(it!=mem.end())return it->second;
        int v=0,hi=-1; bool force=false;
        for(U q=p;q;q&=q-1){
            int u=ix(q),h=pc(g[u]&p);
            if(h<=1){v=u;force=true;break;}
            if(h>hi){hi=h;v=u;}
        }
        U z=p & ~(1u<<v);
        int a=1+alpha(z & ~g[v]);
        if(!force)a=max(a,alpha(z));
        mem.emplace(p,a);return a;
    }
    void step(int t,int first,U once,U twice,U thrice,int best){
        if(t==d){
            U reached=unions[(1<<d)-1],front=reached;
            while(front){
                U next=0;
                for(U q=front;q;q&=q-1)next|=g[ix(q)];
                front=next&~reached;reached|=front;
            }
            if(reached!=full || best!=job.k)return;
            for(int v=0;v<r;v++)
                if(pc(g[v])+int((once>>v)&1)+int((twice>>v)&1)+int((thrice>>v)&1)<d)return;
            Rows out=g;
            int x=r+d;
            for(int i=0;i<d;i++){
                int y=r+i;
                out[x]|=1u<<y;
                out[y]=chosen[i]|(1u<<x);
                for(U q=chosen[i];q;q&=q-1)out[ix(q)]|=1u<<y;
            }
            job.emit(out); return;
        }
        U unavailable=(once & ~cap2)|(twice & ~cap3)|thrice;
        int h=1<<t;
        for(int j=first;j<(int)choices.size();j++){
            U z=choices[j]; if(z&unavailable)continue;
            int b=best;
            for(int s=0;s<h;s++){
                U u=unions[s]|z; unions[h+s]=u;
                int a=pc(unsigned(s))+1;
                if(a+ar<b)continue;
                b=max(b,a+alpha(full & ~u));
                if(b>job.k)break;
            }
            if(b<=job.k){
                chosen[t]=z;
                step(t+1,j,once|z,twice|(once&z),thrice|(twice&z),b);
            }
        }
    }
    void run(){
        int deficit=0;
        for(int v=0;v<r;v++)deficit+=max(0,d-pc(g[v]));
        if(deficit>2*d)return;
        if(d<=1)choices.push_back(0);
        for(U q=cap1;q;q&=q-1){
            U a=q&-q;
            if(d<=2)choices.push_back(a);
            for(U p=(q^a)&~g[ix(a)];p;p&=p-1)choices.push_back(a|(p&-p));
        }
        step(0,0,0,0,0,1+ar);
    }
};
extern "C" {
int has_planar(){return HAVE_PLANAR;}
void *new_job(int n,int k,Sink s){return new Job(n,k,s);}
void extend(void *p,int d,int ar,const U *g){Extend(*(Job*)p,d,ar,g).run();}
void end_job(void *p){delete (Job*)p;}
}
'''
(work/"host.cpp").write_text(native)
cxx = shutil.which("c++") or shutil.which("g++")
assert cxx
subprocess.run([cxx, "-O3", "-std=c++17", "-shared", "-fPIC",
                str(work/"host.cpp"), "-o", str(work/"host.so")], check=True)

driver = r'''
from collections import Counter
import ctypes as C
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, groupby, product
from math import lcm
import json
from pathlib import Path
import time
import networkx as nx
import numpy as np
from scipy.optimize import linprog

base=Path(__file__).resolve().parent
lib=C.CDLL(str(base/"host.so"))
U=C.c_uint32
ptr=C.POINTER(U)
sinktype=C.CFUNCTYPE(None,ptr)
lib.new_job.argtypes=[C.c_int,C.c_int,sinktype]
lib.new_job.restype=C.c_void_p
lib.extend.argtypes=[C.c_void_p,C.c_int,C.c_int,ptr]
lib.end_job.argtypes=[C.c_void_p]
boost=lib.has_planar()
start=time.monotonic()
print("native planar test:",bool(boost),flush=True)

def graph(a):
    g=nx.Graph()
    g.add_nodes_from(range(len(a)))
    g.add_edges_from((v,u) for v,b in enumerate(a) for u in range(v) if b>>u&1)
    return g

def lb(n):
    return (3*n+7)//8

@cache
def parts(n,k,m,lo):
    if n==0: return ((),)
    if m==0 or lb(n)>k: return ()
    out=[]
    for s in range(max(1,lo[0]),n+1):
        for a in range(lb(s),min(s,k-lb(n-s))+1):
            t=(s,a)
            if t<lo:continue
            for tail in parts(n-s,k-a,m-1,t):
                out.append((t,)+tail)
    return tuple(out)

@cache
def catalog(n,k,cubic=False):
    # cubic=True means exactly cubic; False means connected with a free port.
    path=base/f"db-{n}-{k}-{int(cubic)}.json"
    if path.exists():
        return tuple(tuple(g) for g in json.loads(path.read_text()))
    if n==1:return ((0,),) if k==1 and not cubic else ()
    if k<lb(n) or k>=n or (cubic and n%2):return ()
    rows=[]
    errors=[]
    @sinktype
    def accept(p):
        try:
            a=tuple(p[i] for i in range(n))
            if boost or nx.check_planarity(graph(a))[0]:rows.append(a)
        except Exception as e:
            errors.append(e)
    job=lib.new_job(n,k,accept)
    try:
        for d in ((3,) if cubic else (1,2)):
            r=n-d-1
            if r<0:continue
            for partition in parts(r,k-1,2*d,(1,1)):
                pools=[]
                for key,grp in groupby(partition):
                    count=sum(1 for _ in grp)
                    src=catalog(*key)
                    if not src:break
                    pools.append((src,count))
                else:
                    ar=sum(x[1] for x in partition)
                    for blocks in product(*(combinations_with_replacement(src,cnt)
                                            for src,cnt in pools)):
                        a=[]
                        for block in blocks:
                            for comp in block:
                                off=len(a)
                                a.extend(b<<off for b in comp)
                        lib.extend(job,d,ar,(U*max(1,r))(*a))
                        if errors:raise errors[0]
    finally:
        lib.end_job(job)
    tmp=path.with_suffix(".partial")
    tmp.write_text(json.dumps(rows,separators=(",",":")))
    tmp.replace(path)
    print("catalog",n,k,"cubic" if cubic else "ported",len(rows),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    return tuple(rows)

def balance(a):
    n=len(a)
    k=3*n//8
    full=(1<<n)-1
    @cache
    def alpha(p):
        if not p:return 0
        b=p&-p
        return max(alpha(p^b),1+alpha((p^b)&~a[b.bit_length()-1]))
    assert alpha(full)==k
    sets=[]
    def visit(p,h,s):
        if h==0:sets.append(s);return
        while p and alpha(p)>=h:
            b=p&-p;p^=b
            visit(p&~a[b.bit_length()-1],h-1,s|b)
    visit(full,k,0)
    A=np.array([[(s>>v)&1 for s in sets] for v in range(n)],dtype=int)
    sol=linprog(np.zeros(len(sets)),A_eq=A,b_eq=np.full(n,3/8),method="highs-ds")
    if sol.success:
        J=np.flatnonzero(sol.x>1e-10)
        nums=[Fraction(float(sol.x[j])).limit_denominator(10**7) for j in J]
        def ok():
            return (min(nums)>=0 and sum(nums)==1 and
                    all(sum(p for j,p in zip(J,nums) if A[v,j])==Fraction(3,8)
                        for v in range(n)))
        if not ok():
            import sympy as sp
            x,pars=sp.Matrix(A[:,J]).gauss_jordan_solve(sp.ones(n,1)*sp.Rational(3,8))
            assert pars.rows==0
            nums=[Fraction(int(t.p),int(t.q)) for t in x]
        assert ok()
        den=lcm(*(x.denominator for x in nums))
        return len(sets),den,[(sets[j],int(den*x)) for j,x in zip(J,nums)]
    assert sol.status==2,sol.message
    sep=linprog([-3]*n+[8],A_ub=np.column_stack([A.T,-np.ones(len(sets))]),
                b_ub=np.zeros(len(sets)),bounds=[(-1,1)]*n+[(None,None)],method="highs-ds")
    assert sep.success
    for scale in (10,100,1000,10**5,10**7,10**10):
        z=[int(round(x*scale)) for x in sep.x[:n]]
        if 8*max(sum(x for v,x in enumerate(z) if s>>v&1) for s in sets)<3*sum(z):break
    else:raise ArithmeticError("separator needs exact reconstruction")
    shift=1+sum(map(abs,z)); w=[x+shift for x in z]
    @cache
    def mw(p):
        if not p:return 0
        b=p&-p;v=b.bit_length()-1
        return max(mw(p^b),w[v]+mw((p^b)&~a[v]))
    aw=mw(full)
    assert 8*aw<3*sum(w)
    print("COUNTEREXAMPLE",sorted(graph(a).edges()),w,aw,8*aw,3*sum(w),flush=True)
    raise SystemExit

for n in (8,16,24):
    for cubic in (False,True):
        hosts=catalog(n,3*n//8,cubic)
        bydeg=Counter(); nsets=Counter(); certs=[]
        for a in hosts:
            g=graph(a)
            assert nx.is_connected(g) and nx.check_planarity(g)[0] and not any(nx.triangles(g).values())
            assert set(dict(g.degree()).values())<={2,3}
            h,D,cert=balance(a)
            bydeg[sum(b.bit_count()==2 for b in a)]+=1
            nsets[h]+=1
            certs.append((nx.to_graph6_bytes(g,header=False).decode().strip(),D,cert))
        (base/f"cert-{n}-{int(cubic)}.json").write_text(json.dumps(certs))
        print("EXACT",n,"cubic" if cubic else "ported","degree-two histogram",sorted(bydeg.items()),
              "maximum-set histogram",sorted(nsets.items()),flush=True)
'''
(work/"census.py").write_text(driver)
try:
    p=subprocess.run([sys.executable,"-u",str(work/"census.py")],timeout=260)
    print("driver exit:",p.returncode,flush=True)
except subprocess.TimeoutExpired:
    print("Time slice ended; completed catalogs are checkpointed in",work,flush=True)
```
