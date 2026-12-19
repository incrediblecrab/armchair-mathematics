```python
from ctypes import CDLL, POINTER, c_int, c_ulonglong
from itertools import combinations, pairwise
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import os, shlex, subprocess

# Extend the all-t exclusion past m=192. Share each endpoint prime's
# weights across a band of periods; advance both machine coordinates
# by the circular walk instead of rebuilding a length-n binomial row.
clock = monotonic()
T0 = 428  # All allowed m at t=273,...,427 were settled in turn 4.
P = 2**31 - 1
BITS = 4*320 + 64
S = 1 << BITS

def atan_inv(d):
    u, k, v = d, 0, 0
    while (a := S // ((2*k+1)*u)):
        v += a if k % 2 == 0 else -a
        u *= d*d
        k += 1
    return v, k+1

a, ea = atan_inv(5)
b, eb = atan_inv(239)
pi0, pierr = 16*a-4*b, 16*ea+4*eb

def cutoff(m):
    c, err = [], 0
    for r in range(m//2+1):
        x = (pi0*r)//m
        w, total, k = S, S, 0
        while w:
            k += 1
            w = (w*x*x)//(S*S*(2*k-1)*(2*k))
            total += -w if k & 1 else w
        c.append(2*total)
        err = max(err, 12*(pierr+1+2*(k+1)))
    c += [-c[m-r] for r in range(len(c),m+1)]
    assert 2*err*12**(m-1) < S
    thresholds = []
    for j in (1,2,3):
        v = [c[min(i,2*m-i)] for r in range(m) for i in [(r*j)%(2*m)]]
        vals = [x+y+z for parity in (1,2)
                for x,y,z in combinations(v[parity::2],3)]
        vals.sort()
        low = min(y-x for x,y in pairwise(vals) if y-x>err)-err
        assert low>0
        g = max(0,BITS+1-low.bit_length())
        assert (low<<g)>=S
        den = 14*(j+1)
        s = (m*m*(g+(12*m**3-1).bit_length())+den-1)//den
        thresholds.append((s-1+14)//15)
    return max(thresholds)

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint32_t;
using W=uint64_t;
const U P=2147483647;
struct V{U x=0,y=0;};
static U plusp(U a,U b,U p){U s=a+b;return s>=p?s-p:s;}
static V add(V a,V b,U p){return {plusp(a.x,b.x,p),plusp(a.y,b.y,p)};}
static W key(V a,U p){return (W)a.x*p+a.y;}
struct Test{U p;int d;vector<V>w;};
struct Band{int m,stop;vector<U>b,v;};
struct Sub{V v{};W tag=0;int n=0;array<int,3>a{};};
struct State{int ne=0,no=0;array<int,6>a{};};
static vector<Band> bands;
static vector<bool> prime;
static vector<array<int,7>> hits;
static vector<U> binom(int d,U p){
    vector<U>b(d+1,1),inv(d+1,1);
    for(U k=2;k<=(U)d;k++)inv[k]=p-(W)(p/k)*inv[p%k]%p;
    for(int k=1;k<=d;k++)b[k]=(W)b[k-1]*(d+1-k)%p*inv[k]%p;
    return b;
}
extern "C" void init(int lo,int hi,int t0,const int* stop){
    bands.clear();
    int maxstop=*max_element(stop,stop+hi-lo+1), nmax=30*maxstop+4;
    prime.assign(nmax+1,true);
    for(int i=2;i*i<=nmax;i++)if(prime[i])
        for(int j=i*i;j<=nmax;j+=i)prime[j]=false;
    int s=15*t0+1;
    auto raw=binom(2*s,P);
    for(int m=lo;m<=hi;m++){
        int L=2*m;
        vector<U>b(L,0);
        int a=(L-s%L)%L;
        for(U x:raw){b[a]=plusp(b[a],x,P);if(++a==L)a=0;}
        b.resize(m+1);
        bands.push_back({m,stop[m-lo],move(b),vector<U>(m+1)});
    }
}
static void walk(const vector<U>&b,vector<U>&v,int m){
    v[0]=plusp(plusp(b[0],b[1],P),plusp(b[0],b[1],P),P);
    for(int i=1;i<m;i++)
        v[i]=plusp(plusp(b[i],b[i],P),plusp(b[i-1],b[i+1],P),P);
    v[m]=plusp(plusp(b[m],b[m-1],P),plusp(b[m],b[m-1],P),P);
}
static vector<Sub> subsets(const vector<int>&ids,const vector<V>&w,U p){
    vector<Sub> v(1);
    for(int a:ids){
        int lim=v.size();
        for(int i=0;i<lim;i++)if(v[i].n<3){
            Sub u=v[i];u.a[u.n++]=a;u.v=add(u.v,w[a],p);u.tag=key(u.v,p);
            v.push_back(u);
        }
    }
    return v;
}
static void sieve(Band&B,int h,const vector<Test>&tests,unsigned long long*st){
    int m=B.m,L=2*m,end=0;
    vector<array<int,2>>pos(m);
    vector<int>at(L,-1),stamp(m,-1);
    vector<V>w(m);
    for(int a=1;a<m;a++){
        int x=(h-a)%L,y=(h+a)%L;
        if(x>y)swap(x,y);
        assert(x!=y && at[x]==-1); pos[a]={x,y};at[x]=a;end=max(end,x);
    }
    vector<State>live(1);
    int prev=-1;
    for(const Test&T:tests){
        U p=T.p;int d=T.d;
        auto weight=[&](int a){
            if(stamp[a]!=d){
                stamp[a]=d;V s{};
                for(int r:pos[a])for(int k=r;k<=d;k+=L)s=add(s,T.w[k],p);
                w[a]=s;
            }
            return w[a];
        };
        vector<int>ev,od;
        for(int k=prev+1;k<=min(end,d);k++)if(at[k]>=0){
            int a=at[k];weight(a);(a%2?od:ev).push_back(a);
        }
        auto es=subsets(ev,w,p),os=subsets(od,w,p);
        sort(es.begin(),es.end(),[](auto&a,auto&b){return a.tag<b.tag;});
        vector<State>next;
        for(const auto&s:live){
            V v{};
            for(int i=0;i<s.ne;i++)v=add(v,weight(s.a[i]),p);
            for(int i=0;i<s.no;i++)v=add(v,weight(s.a[3+i]),p);
            for(const auto&o:os)if(s.no+o.n<=3){
                V sum=add(v,o.v,p);
                W target=key({sum.x?p-sum.x:0,sum.y?p-sum.y:0},p);
                auto it=lower_bound(es.begin(),es.end(),target,
                    [](const Sub&a,W t){return a.tag<t;});
                for(;it!=es.end()&&it->tag==target;++it){
                    if(s.ne+it->n>3)continue;
                    State z=s;
                    for(int i=0;i<it->n;i++)z.a[z.ne++]=it->a[i];
                    for(int i=0;i<o.n;i++)z.a[3+z.no++]=o.a[i];
                    if(z.ne==3&&z.no==3){
                        ++st[1];
                        auto sum3=[&](const vector<U>&b,int i){
                            return plusp(plusp(b[z.a[i]],b[z.a[i+1]],P),b[z.a[i+2]],P);
                        };
                        if(sum3(B.v,0)==sum3(B.v,3)){
                            ++st[2];
                            if(sum3(B.b,0)==sum3(B.b,3)){
                                ++st[3];
                                hits.push_back({m,z.a[0],z.a[1],z.a[2],z.a[3],z.a[4],z.a[5]});
                            }
                        }
                    }else if(d<end)next.push_back(z);
                }
            }
        }
        if(d>=end)return;
        prev=d;live.swap(next);
    }
    assert(false);
}
extern "C" int step(int t,unsigned long long*st){
    int h=15*t+2,n=2*h,mmax=bands.back().m;
    vector<Test> tests;
    for(int p=n-1;p>h;p-=2)if(prime[p]){
        int d=n-p;auto b=binom(d,p);Test T{(U)p,d,vector<V>(d+1)};
        for(int k=0;k<=d;k++){
            U x=k%2?p-b[k]:b[k];
            T.w[k]={x,(U)((W)x*(h-k)%p*(h-k)%p)};
        }
        tests.push_back(move(T));
        if(d>=2*mmax)break;
    }
    hits.clear();
    for(auto&B:bands)if(t<B.stop){
        ++st[0];
        walk(B.b,B.v,B.m);
        sieve(B,h,tests,st);
        for(int i=0;i<7;i++){walk(B.v,B.b,B.m);walk(B.b,B.v,B.m);}
        B.b.swap(B.v);
    }
    return hits.size();
}
extern "C" int get(int i,int j){return hits[i][j];}
"""

def exact(t,m,E,O):
    h,L=15*t+2,2*m
    def row(d):
        x=1
        for k in range(d+1):
            yield k,x
            x=x*(d-k)//(k+1)
    common=[]
    for s in (h,h-1):
        b=[0]*L
        for k,x in row(2*s):
            b[(k-s)%L]+=x
        e,o=sum(b[a] for a in E),sum(b[a] for a in O)
        if e!=o:return False
        common.append(hex(e))
    R={a%L for d in E+O for a in (d,-d)}
    mom=[0]*4
    for k,x in row(2*h):
        if (k-h)%L in R:
            u=-x if k&1 else x
            for j in range(4):
                mom[j]+=u
                u*=k
    assert mom==[0]*4
    print("CERTIFICATE",t,m,E,O,"common vector hex",common,"paper moments",mom,flush=True)
    return True

def run(lib):
    lib.init.argtypes=[c_int,c_int,c_int,POINTER(c_int)]
    lib.init.restype=None
    lib.step.argtypes=[c_int,POINTER(c_ulonglong)]
    lib.get.argtypes=[c_int,c_int]
    st=(c_ulonglong*4)()
    total=0
    for lo in range(193,321,8):
        hi=lo+7
        stops=[]
        for m in range(lo,hi+1):
            if monotonic()-clock>260:
                print("STOP before next finite sweep; all t settled through m",lo-1,flush=True)
                return
            stops.append(cutoff(m))
        print("certified tail starts, m",lo,"through",hi,stops,flush=True)
        lib.init(lo,hi,T0,(c_int*8)(*stops))
        sizes=[comb((m-1)//2,3)*comb(m//2,3) for m in range(lo,hi+1)]
        for t in range(T0,max(stops)):
            count=lib.step(t,st)
            for i in range(count):
                v=[lib.get(i,j) for j in range(7)]
                if exact(t,v[0],v[1:4],v[4:]):return
            total+=sum(z for z,s in zip(sizes,stops) if t<s)
            if t%32==0 and monotonic()-clock>260:
                print("STOP all t settled through m",lo-1,
                      "; m",lo,"through",hi,"finite scan through t",t,
                      "; cumulative blocks/full prefixes/one/two",list(st),
                      "profile choices",total,flush=True)
                return
        print("all t>=273 settled through m",hi,
              "new cumulative blocks/full prefixes/one/two",list(st),
              "profile choices",total,"elapsed",round(monotonic()-clock,1),flush=True)

with TemporaryDirectory() as d:
    c,so=Path(d)/"band.cpp",Path(d)/"band.so"
    c.write_text(src)
    subprocess.run(shlex.split(os.environ.get("CXX","c++"))+
                   ["-std=c++17","-O3","-shared","-fPIC",str(c),"-o",str(so)],check=True)
    run(CDLL(str(so)))
```
