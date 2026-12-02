```python
from ctypes import CDLL, POINTER, c_int, c_ulonglong
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import os, shlex, subprocess

# Scan the remaining, much larger half-periods using an endpoint sieve.
# For p prime, h < p <= n, put D=n-p. Lucas and reflection give
#   moment_j(F) = 2 sum_{k=0}^D (-1)^k C(D,k)(k-h)^j F(k)  mod p
# for centered moments j=0,2. Thus once the selected offsets visible
# in [0,D] are known, no later offset can repair a failed congruence.
start = monotonic()
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
using namespace std;
struct Vec { int x=0, y=0; };
static Vec add(Vec a, Vec b, int p) {
    long long x=(long long)a.x+b.x, y=(long long)a.y+b.y;
    return {(int)(x>=p?x-p:x),(int)(y>=p?y-p:y)};
}
static Vec neg(Vec a,int p){return {a.x?p-a.x:0,a.y?p-a.y:0};}
static uint64_t key(Vec a,int p){return (uint64_t)a.x*p+a.y;}
struct Test{int p,D; vector<Vec> w;};
struct Sub{Vec v; uint64_t tag=0; int n=0; int a[3]={};};
struct State{int ne=0,no=0; array<int,6>a{};};
static int h,n;
static const int P=2147483647;
static vector<int> row[2];
static vector<Test> tests;
static vector<array<int,6>> hits;
static vector<int> binom(int d,int p){
    vector<int>b(d+1,1),inv(d+1,1);
    for(int k=2;k<=d;k++) inv[k]=p-(long long)(p/k)*inv[p%k]%p;
    for(int k=1;k<=d;k++) b[k]=(long long)b[k-1]*(d+1-k)%p*inv[k]%p;
    return b;
}
extern "C" void init(int t){
    h=15*t+2; n=2*h; tests.clear();
    row[0]=binom(n,P); row[1]=binom(n-2,P);
    vector<bool> prime(n+1,true);
    for(int i=2;i*i<=n;i++) if(prime[i])
        for(int j=i*i;j<=n;j+=i) prime[j]=false;
    for(int p=n;p>h;p--) if(prime[p]){
        int D=n-p;
        auto b=binom(D,p);
        Test test{p,D,vector<Vec>(D+1)};
        for(int k=0;k<=D;k++){
            int u=k%2?p-b[k]:b[k];
            test.w[k]={u,(int)((long long)u*(h-k)%p*(h-k)%p)};
        }
        tests.push_back(move(test));
    }
}
static vector<Sub> subsets(const vector<int>& ids, const vector<Vec>& w,int p){
    vector<Sub> v(1);
    for(int a:ids) {
        size_t lim=v.size();
        for(size_t i=0;i<lim;i++) if(v[i].n<3) {
            Sub s=v[i]; s.a[s.n++]=a; s.v=add(s.v,w[a],p); s.tag=key(s.v,p);
            v.push_back(s);
        }
    }
    return v;
}
// stats: prime blocks, six-offset choices passing their prefix sieve,
// first-coordinate machine-prime hits among those choices, max live states.
extern "C" int scan(int m,unsigned long long* stats){
    const int L=2*m;
    hits.clear();
    vector<array<int,2>> pos(m);
    vector<int> at(L,-1);
    int end=0;
    for(int a=1;a<m;a++){
        int i=(h-a)%L,j=(h+a)%L;
        assert(i!=j);
        if(i>j) swap(i,j);
        pos[a]={i,j}; assert(at[i]==-1); at[i]=a; end=max(end,i);
    }
    assert(tests.back().D>=end);
    vector<Vec> machine(m);
    for(int c=0;c<2;c++){
        vector<int>b(L);
        int s=h-c, a=(L-s%L)%L;
        for(int u:row[c]){
            long long x=(long long)b[a]+u;
            b[a]=(int)(x>=P?x-P:x);
            if(++a==L)a=0;
        }
        for(a=1;a<m;a++) (c?machine[a].y:machine[a].x)=b[a];
    }
    vector<State> live(1);
    vector<Vec>w(m);
    vector<int> stamp(m,-1);
    int prev=-1;
    for(const Test& test:tests){
        int p=test.p,D=test.D;
        stats[0]++;
        auto weight=[&](int a){
            if(stamp[a]!=D){
                stamp[a]=D; Vec u{};
                for(int r:pos[a])
                    for(int k=r;k<=D;k+=L) u=add(u,test.w[k],p);
                w[a]=u;
            }
            return w[a];
        };
        vector<int> ev,od;
        for(int k=prev+1;k<=min(end,D);k++) if(at[k]>=0){
            int a=at[k]; weight(a); (a%2?od:ev).push_back(a);
        }
        auto es=subsets(ev,w,p), os=subsets(od,w,p);
        sort(es.begin(),es.end(),[](auto& a,auto& b){return a.tag<b.tag;});
        vector<State> next;
        for(const State& s:live){
            Vec v{};
            for(int i=0;i<s.ne;i++)v=add(v,weight(s.a[i]),p);
            for(int i=0;i<s.no;i++)v=add(v,weight(s.a[3+i]),p);
            for(const Sub& o:os) if(s.no+o.n<=3){
                uint64_t target=key(neg(add(v,o.v,p),p),p);
                auto it=lower_bound(es.begin(),es.end(),target,
                    [](const Sub& a,uint64_t b){return a.tag<b;});
                for(;it!=es.end() && it->tag==target;++it){
                    if(s.ne+it->n>3)continue;
                    State z=s;
                    for(int i=0;i<it->n;i++)z.a[z.ne++]=it->a[i];
                    for(int i=0;i<o.n;i++)z.a[3+z.no++]=o.a[i];
                    if(z.ne==3 && z.no==3){
                        stats[1]++;
                        Vec e{},o2{};
                        for(int i=0;i<3;i++){
                            e=add(e,machine[z.a[i]],P);
                            o2=add(o2,machine[z.a[i+3]],P);
                        }
                        if(e.x==o2.x){
                            stats[2]++;
                            if(e.y==o2.y)hits.push_back(z.a);
                        }
                    } else if(D<end)next.push_back(z);
                }
            }
        }
        stats[3]=max(stats[3],(unsigned long long)next.size());
        if(D>=end)break;
        live.swap(next); prev=D;
    }
    return (int)hits.size();
}
extern "C" int gethit(int i,int j){return hits[i][j];}
"""

def exact(t, m, E, O):
    h, L = 15*t+2, 2*m
    def coeffs(d):
        x = 1
        for k in range(d+1):
            yield k,x
            x = x*(d-k)//(k+1)
    common = []
    for s in (h,h-1):
        b = [0]*L
        for k,x in coeffs(2*s):
            b[(k-s)%L] += x
        u,v = sum(b[a] for a in E),sum(b[a] for a in O)
        if u!=v: return False
        common.append(hex(u))
    R = {a%L for d in E+O for a in (d,-d)}
    mom = [sum((-1)**(k%2)*c*k**j for k,c in coeffs(2*h)
               if (k-h)%L in R) for j in range(4)]
    assert mom==[0]*4
    print("CERTIFICATE",t,m,E,O,"common vector hex",common,"paper moments",mom,flush=True)
    return True

def run(lib):
    lib.init.argtypes=[c_int]; lib.init.restype=None
    lib.scan.argtypes=[c_int,POINTER(c_ulonglong)]
    lib.gethit.argtypes=[c_int,c_int]
    stats=(c_ulonglong*4)()
    total=blocks=double=0
    for t in range(273,1001):
        h=15*t+2
        lib.init(t)
        for m in range(193,h//2+1):
            cnt=lib.scan(m,stats)
            blocks+=1
            total+=comb((m-1)//2,3)*comb(m//2,3)
            double+=cnt
            for i in range(cnt):
                v=[lib.gethit(i,j) for j in range(6)]
                if exact(t,m,v[:3],v[3:]):return
            if monotonic()-start>263:
                print("STOP completed through (t,m)",(t,m),
                      "new (t,m) blocks",blocks,"choices",total,
                      "prefix blocks, full prefixes, first-coordinate hits, peak live",
                      list(stats),"two-coordinate hits",double,flush=True)
                return
        if t<277 or t%5==0:
            print("ALL permitted m settled for t=273..",t,"last m",h//2,
                  "new (t,m) blocks",blocks,"choices",total,
                  "sieve stats",list(stats),"two-coordinate hits",double,
                  "elapsed",round(monotonic()-start,1),flush=True)

with TemporaryDirectory() as d:
    c,so=Path(d)/"endpoint.cpp",Path(d)/"endpoint.so"
    c.write_text(src)
    subprocess.run(shlex.split(os.environ.get("CXX","c++"))+
                   ["-std=c++17","-O3","-shared","-fPIC",str(c),"-o",str(so)],check=True)
    run(CDLL(str(so)))
```
