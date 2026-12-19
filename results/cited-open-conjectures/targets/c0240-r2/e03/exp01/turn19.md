```python
from collections import Counter
from ctypes import CDLL, POINTER, c_int
from itertools import combinations, combinations_with_replacement
from math import gcd
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import shutil
import subprocess

# Finish c=9 for composite orders. Two quotient reductions make the
# parameter enumeration small enough. Write alpha(C) for the hole optimum.
# A family with every symmetric difference contained in a C-window has
# size <=alpha(C): coordinate down-compressions preserve that difference
# condition, and in a downset compare H with J\H to cover H union J.
#
# For n even, pair antipodes. Let A be the occupied pairs of C in the
# quotient, E the full pairs. Project holes to their vector of pair
# parities: pairwise differences are supported in A-windows. Within a
# parity fiber, any unequal pair differs in BOTH coordinates, so the
# second-bit vectors have differences in E-windows. Thus
# alpha_n(C) <= alpha_(n/2)(A)*alpha_(n/2)(E). This uses no linear
# certificate on either quotient. Since |A|+|E|=9, only the odd-order
# c=9 problem remains, by descent and the previous c<=8 results.
#
# For a step of order 3 with two full cosets and three singleton
# cosets, take parity on each triple. Within a fixed parity fiber,
# any differing triple has at least two differences, hence is full
# in the witnessing window. Its remaining two bits each give a
# quotient difference family for the two full cosets. Bound: 32*4*4.
# The same argument handles three full cosets (8*8*8).
#
# Odd order with overlap >=6 leaves at most three paths. The only
# template of dimension >3 is precisely the order-three case above.

native = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using C=array<int,9>;using U=__uint128_t;
struct Hash{size_t operator()(U x)const{return uint64_t(x)^(uint64_t(x>>64)*11400714819323198485ull);}};
int pc(int x){return __builtin_popcount(x);}
int lo(int x){return __builtin_ctz(x);}
int mod(int x,int n){x%=n;return x<0?x+n:x;}
extern "C" int bound(const int *d){
    U a[9][512],W[9];int s[512]={},cnt[10]={1};
    for(int j=0;j<9;++j){
        a[j][0]=0;
        for(int h=1;h<512;++h)a[j][h]=a[j][h&(h-1)]|(U(1)<<d[9*j+lo(h)]);
        W[j]=a[j][511];
    }
    for(int h=1;h<512;++h){
        U H=a[lo(h)][h];
        for(int j=0;j<9;++j)if(!(H&~W[j]))s[h]|=1<<j;
        if(pc(s[h])>=2)++cnt[pc(h)];
    }
    for(int k=1;k<=9;++k)cnt[k]+=cnt[k-1];
    for(int h=1;h<512;++h){
        int k=pc(h),r=pc(s[h]),u=1<<k;
        if(r<2 || u+r*(cnt[k]-u)<=512)continue;
        unordered_set<U,Hash>A;A.insert(0);
        for(int ts=s[h];ts;ts&=ts-1){
            auto& v=a[lo(ts)];
            for(int y=1;y<512;++y)if(pc(y)<=k && pc(s[y])>=2)A.insert(v[y]);
            if(A.size()>512)return 0;
        }
    }
    return 1;
}
bool prime(int n){if(n<2)return false;for(int k=2;k*k<=n;++k)if(n%k==0)return false;return true;}
bool code(int n,const C& c){
    vector<array<int,9>>win(n),at(n);
    unsigned seed=n;for(int i:c)seed=seed*31+i;
    mt19937 gen(seed);
    for(int t=0;t<n;++t)for(int j=0;j<9;++j){
        int i=(c[j]+t)%n;win[t][j]=i;at[i][j]=t;
    }
    vector<int> col(n),r(n),bad(n);
    auto rank=[&](int t,int skip){
        int piv[9]={},d=0;
        for(int i:win[t])if(i!=skip){
            int x=col[i];
            while(x){int k=lo(x);if(piv[k])x^=piv[k];else{piv[k]=x;++d;break;}}
        }return d;
    };
    for(int z=0;z<4;++z){
        for(int&x:col)x=1+gen()%511;
        for(int t=0;t<n;++t)r[t]=rank(t,-1);
        for(int step=0;step<6*n+180;++step){
            int num=0;
            for(int t=0;t<n;++t)if(r[t]<9)bad[num++]=t;
            if(!num){
                for(auto&w:win){
                    int v[512]={};bool used[512]={};used[0]=true;
                    for(int h=1;h<512;++h){
                        v[h]=v[h&(h-1)]^col[w[lo(h)]];
                        assert(!used[v[h]]);used[v[h]]=true;
                    }
                }
                return true;
            }
            int t=bad[gen()%num],list[9],k=0;
            for(int i:win[t])if(rank(t,i)==r[t])list[k++]=i;
            assert(k);int i=list[gen()%k],loss[512]={};
            for(int b:at[i]){
                bool in[512]={};in[0]=true;int span[256]={},s=1;
                for(int j:win[b])if(j!=i && !in[col[j]]){
                    for(int a=0;a<s;++a){int v=span[a]^col[j];span[s+a]=v;in[v]=true;}s*=2;
                }
                for(int a=0;a<s;++a)++loss[span[a]];
            }
            int best=10,numBest=0,pick=0;
            for(int x=1;x<512;++x){
                if(loss[x]<best){best=loss[x];numBest=0;}
                if(loss[x]==best && gen()%++numBest==0)pick=x;
            }
            col[i]=(gen()%49)?pick:1+gen()%511;
            for(int b:at[i])r[b]=rank(b,-1);
        }
    }return false;
}
set<pair<int,C>> seen;
long long stats[7]={};
int maxorder=0;
C tk(int n,const C& c){
    C best=c;
    for(int j:c){C v;for(int i=0;i<9;++i)v[i]=mod(c[i]-j,n);
        sort(v.begin(),v.end());best=min(best,v);}
    return best;
}
void inspect(int n,C c){
    int g=n,first=c[0];
    for(int &x:c){x=mod(x-first,n);g=gcd(g,x);}
    for(int &x:c)x/=g;
    n/=g;sort(c.begin(),c.end());
    if(adjacent_find(c.begin(),c.end())!=c.end())return;
    assert(n%2);++stats[0];maxorder=max(maxorder,n);
    if(n<=27){++stats[1];return;}
    if(prime(n)){++stats[2];return;}
    if(seen.count({n,tk(n,c)}))return;
    for(int a=1;a<n;++a)if(gcd(n,a)==1){
        C v;for(int i=0;i<9;++i)v[i]=a*c[i]%n;
        sort(v.begin(),v.end());seen.insert({n,tk(n,v)});
    }
    ++stats[3];
    vector<int> id(n,-1);int d[81],num=0;
    for(int j=0;j<9;++j)for(int i=0;i<9;++i){
        int x=mod(c[i]-c[j],n);if(id[x]<0)id[x]=num++;d[9*j+i]=id[x];
    }
    if(bound(d)){++stats[4];return;}
    if(code(n,c)){++stats[5];return;}
    ++stats[6];printf("OPEN n=%d C=",n);for(int x:c)printf(" %d",x);puts("");fflush(stdout);
}
extern "C" void actual(int n,const int *c){C v;copy(c,c+9,v.begin());inspect(n,v);}
extern "C" void finishline(const int* X,int D,const int* F,int degree){
    set<pair<int,int>> sums,cuts,params;
    for(int i=0;i<9;++i)for(int j=i;j<9;++j){
        if(degree==2)sums.insert({X[i]+X[j],(F[i]+F[j])%D});
        else for(int k=j;k<9;++k)sums.insert({X[i]+X[j]+X[k],(F[i]+F[j]+F[k])%D});
    }
    for(auto [s,f]:sums)for(auto [t,h]:sums)if(s>t)cuts.insert({s-t,mod(f-h,D)});
    for(auto [u,f]:cuts)for(int j=0;j<u;++j){
        int q=D*u,p=mod(j*D-f,q),g=gcd(p,q);
        if((q/g)%2)params.insert({p/g,q/g});
    }
    for(auto [p,q]:params){
        int n=lcm(q,D);C c;
        for(int i=0;i<9;++i)c[i]=mod(F[i]*(n/D)+X[i]*p*(n/q),n);
        inspect(n,c);
    }
}
extern "C" void report(){
    printf("distinct-point placements / order<=27 / prime>27 / other affine classes / union bound / code / open:");
    for(auto v:stats)printf(" %lld",v);printf("; max_order=%d\n",maxorder);
    puts(stats[6]?"NOT_CLOSED":"ALL_CYCLIC_ORDERS_c9_ALPHA_512_OPT_SURPLUS_0");fflush(stdout);
}
'''

def parts(n,k,cap,lo=1):
    if not k:
        if n==0:
            yield ()
        return
    for j in range(lo,min(cap,n//k)+1):
        for p in parts(n-j,k-1,cap,j):
            yield (j,)+p

def bez(a,b):
    if not b:
        return abs(a), (1 if a>=0 else -1), 0
    g,x,y = bez(b,a%b)
    return g,y,x-a//b*y

def linekey(v,D,F):
    opts = []
    for sign in (-1,1):
        V = [sign*x for x in v]
        lo = min(V)
        V = [x-lo for x in V]
        g = gcd(*V)
        X = tuple(x//g for x in V)
        k = min(x for x in X if x)
        E = k*D
        for i in range(9):
            if X[i]:
                continue
            for b in range(9):
                if X[b]!=k:
                    continue
                for j in range(k):
                    u = j*D+F[i]-F[b]
                    H = tuple((k*(f-F[i])+u*x)%E for f,x in zip(F,X))
                    z = gcd(E,*H)
                    if E//z%2:
                        opts.append((tuple(sorted(zip(X,(h//z for h in H)))),E//z))
    coords,E = min(opts)
    return (tuple(x for x,f in coords),),E,tuple(f for x,f in coords)

rng = Random(919)
seen,patterns = set(),{}
counts,passing = Counter(),Counter()
a9,a81 = c_int*9,c_int*81
T = {k:list(combinations_with_replacement(range(9),k)) for k in (2,3)}

def visit(A,D,F):
    assert D%2 and A
    if len(set(zip(zip(*A),F)))!=9:
        return
    dim = len(A)
    if dim==1:
        A,D,F = linekey(A[0],D,F)
    obj = (A,D,F)
    if obj in seen:
        return
    seen.add(obj)
    counts[dim] += 1
    pts = list(zip(zip(*A),F))
    lab = {}
    dif = bytes(lab.setdefault((tuple(a-b for a,b in zip(x,y)),(f-h)%D),len(lab))
                for y,h in pts for x,f in pts)
    if dif not in patterns:
        patterns[dif] = bool(lib.bound(a81(*dif)))
    easy = patterns[dif]
    degree = 2 if easy else 3
    if not easy:
        passing[dim] += 1
        # The generic ternary stratum maps to ANY specialization with
        # precisely the same pair equalities. This preserves all true
        # triple equalities and injects anchored points (differences).
        # Extra triple equalities at the image cannot hurt the upper bound.
        distinct = len({(tuple(r[i]+r[j] for r in A),(F[i]+F[j])%D)
                        for i,j in T[2]})
        found = False
        for m in range(1,2056,2):
            n = D*m
            for _ in range(10):
                u = [rng.randrange(n) for _ in A]
                C = tuple((f*m+sum(s*r[i] for s,r in zip(u,A)))%n for i,f in enumerate(F))
                if len({(C[i]+C[j])%n for i,j in T[2]})==distinct:
                    assert len(set(C))==9
                    lib.actual(n,a9(*C))
                    found = True
                    break
            if found:
                break
        assert found
    if dim==1:
        lib.finishline(a9(*A[0]),D,a9(*F),degree)
        return
    sums = {(tuple(sum(r[i] for i in t) for r in A),sum(F[i] for i in t)%D)
            for t in T[degree]}
    cuts = {(tuple(i-j for i,j in zip(x,y)),(f-h)%D)
            for x,f in sums for y,h in sums if x>y}
    for U,f in cuts:
        B,V = list(A),list(U)
        for j in range(1,dim):
            a,b = V[0],V[j]
            if b:
                g,h,k = bez(a,b)
                X,Y = B[0],B[j]
                B[0] = tuple(h*x+k*y for x,y in zip(X,Y))
                B[j] = tuple((-b//g)*x+(a//g)*y for x,y in zip(X,Y))
                V[0],V[j] = g,0
        g,X = V[0],B[0]
        if g<0:
            g,X = -g,tuple(-x for x in X)
        E = D*g
        for j in range(g):
            v = j*D-f
            if (E//gcd(E,v))%2==0:
                continue
            H = tuple((g*y+v*x)%E for x,y in zip(X,F))
            z = gcd(E,*H)
            visit(tuple(B[1:]),E//z,tuple(y//z for y in H))

with TemporaryDirectory() as td:
    path,so = Path(td)/"nine.cpp",Path(td)/"nine.so"
    path.write_text(native,encoding="ascii")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(path),"-o",str(so)],
                   check=True,timeout=30)
    lib = CDLL(str(so))
    ptr = POINTER(c_int)
    lib.bound.argtypes,lib.bound.restype = [ptr],c_int
    lib.actual.argtypes,lib.actual.restype = [c_int,ptr],None
    lib.finishline.argtypes,lib.finishline.restype = [ptr,c_int,ptr,c_int],None
    lib.report.argtypes,lib.report.restype = [],None
    for q in (0,3,5,7,9):
        for cyc in (range(1,9//q+1) if q else (0,)):
            for u in range(4):
                for ps in parts(9-q*cyc,u,q-1 if q else 9):
                    if q==3 and ((cyc,ps)==(2,(1,1,1)) or cyc==3):
                        continue
                    lens = (q,)*cyc+ps
                    k = len(lens)-1+int(not q)
                    if not k:
                        assert q==9 and cyc==1
                        continue
                    assert 1<=k<=3
                    F,A = [],[[] for _ in range(k)]
                    for j,h in enumerate(lens):
                        for i in range(h):
                            F.append(i if q else 0)
                            for v in range(k):
                                A[v].append(i if not q and v==k-1 else int(j==v+1))
                    visit(tuple(map(tuple,A)),q or 1,tuple(F))
        print("completed step-order template",q,"cosets by dimension",dict(counts),
              "passing",dict(passing),"labeled pair patterns",len(patterns),flush=True)
    lib.report()
```
