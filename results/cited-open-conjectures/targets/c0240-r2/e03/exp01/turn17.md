```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# The only c=8 gap is zero-dimensional pair-sum strata. Reach each
# such point by imposing one more pair equality on a line from turn 15.
# This avoids enumerating all eight-subsets at orders up to 128.
def parts(n,k,cap,lo=1):
    if not k:
        if n==0:
            yield ()
        return
    for j in range(lo,min(cap,n//k)+1):
        for p in parts(n-j,k-1,cap,j):
            yield (j,)+p

P = list(combinations_with_replacement(range(8),2))
R = [(*p,*q) for p,q in combinations(P,2) if set(p).isdisjoint(q)]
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
        for i in range(8):
            if X[i]:
                continue
            for b in range(8):
                if X[b]!=k:
                    continue
                for j in range(k):
                    u = j*D+F[i]-F[b]
                    H = tuple((k*(f-F[i])+u*x)%E for f,x in zip(F,X))
                    z = gcd(E,*H)
                    opts.append((tuple(sorted(zip(X,(h//z for h in H)))),E//z))
    coords,E = min(opts)
    return tuple(x for x,f in coords),E,tuple(f for x,f in coords)

higher,lines = set(),set()
def visit(A,D,F):
    if not A:
        assert D<=8  # a whole single coset
        return
    if len(set(zip(zip(*A),F)))!=8:
        return
    if len(A)==1:
        lines.add(linekey(A[0],D,F))
        return
    if (A,D,F) in higher:
        return
    higher.add((A,D,F))
    cuts = set()
    for a,b,c,d in R:
        U = tuple(x[a]+x[b]-x[c]-x[d] for x in A)
        if not any(U):
            continue
        f = (F[a]+F[b]-F[c]-F[d])%D
        if next(x for x in U if x)<0:
            U,f = tuple(-x for x in U),(-f)%D
        cuts.add((U,f))
    for U,f in cuts:
        B,V = list(A),list(U)
        for j in range(1,len(B)):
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
        E = g*D
        for j in range(g):
            H = tuple((g*y+(j*D-f)*x)%E for x,y in zip(X,F))
            z = gcd(E,*H)
            visit(tuple(B[1:]),E//z,tuple(y//z for y in H))

for q in (0,2,3,4,5,6,7,8):
    for cyc in (range(1,8//q+1) if q else (0,)):
        for u in range(4):
            for ps in parts(8-q*cyc,u,q-1 if q else 8):
                lens = (q,)*cyc+ps
                k = len(lens)-1+int(not q)
                F,A = [],[[] for _ in range(k)]
                for j,h in enumerate(lens):
                    for i in range(h):
                        F.append(i if q else 0)
                        for v in range(k):
                            A[v].append(i if not q and v==k-1 else int(j==v+1))
                visit(tuple(map(tuple,A)),q or 1,tuple(F))
assert len(lines)==3788
print("distinct lines regenerated",len(lines),"higher dimensions",
      sorted(Counter(len(A) for A,D,F in higher).items()),flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <set>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using U=__uint128_t; using L=uint64_t;
struct Hash{size_t operator()(U x) const {
    return L(x) ^ (L(x>>64)*0x9e3779b97f4a7c15ULL);
}};
int pc(U x){return __builtin_popcountll(L(x))+__builtin_popcountll(L(x>>64));}
int low(U x){return L(x)?__builtin_ctzll(L(x)):64+__builtin_ctzll(L(x>>64));}
U bit(int i){return U(1)<<i;}
U full(int n){return ~U(0)>>(128-n);}
U rot(U x,int t,int n){return t?((x<<t)&full(n))|(x>>(n-t)):x;}
U tk(U x,int n){
    U b=x;
    for(U p=x;p;p&=p-1){int i=low(p);if(i)b=min(b,rot(x,n-i,n));}
    return b;
}
unordered_set<U,Hash> seen[129];
vector<int> units[129];
long long totals[7]={},by[129][7]={};
void inc(int n,int j){++by[n][j];++totals[j];}

bool coarse(int n,const array<int,8>& C){
    U W[256],loc[256],one[8]={};
    for(int i=0;i<8;++i)for(int x:C)one[i]|=bit((C[i]-x+n)%n);
    W[0]=full(n);loc[0]=0;
    int cnt[9]={1};
    for(int h=1;h<256;++h){
        int i=__builtin_ctz(h),p=h&(h-1);
        W[h]=W[p]&one[i];loc[h]=loc[p]|bit(C[i]);
        if(pc(W[h])>=2)++cnt[__builtin_popcount(h)];
    }
    for(int k=1;k<=8;++k)cnt[k]+=cnt[k-1];
    for(int h=1;h<256;++h){
        int k=__builtin_popcount(h),r=pc(W[h]),s=1<<k;
        if(r<2 || s+r*(cnt[k]-s)<=256)continue;
        unordered_set<U,Hash> A;
        for(U ts=W[h];ts;ts&=ts-1){
            int t=low(ts);
            for(int y=0;y<256;++y)
                if(__builtin_popcount(y)<=k && (W[y]&(W[y]-1)))
                    A.insert(rot(loc[y],t,n));
            if(A.size()>256)return false;
        }
    }
    return true;
}
int rk(const array<int,8>& w,const vector<int>& col,int skip=-1){
    int piv[8]={},d=0;
    for(int i:w)if(i!=skip){
        int x=col[i];
        while(x){
            int k=__builtin_ctz(x);
            if(piv[k])x^=piv[k];else{piv[k]=x;++d;break;}
        }
    }
    return d;
}
int basis(int n,const array<int,8>& C,U mask){
    vector<array<int,8>> win(n),at(n);
    for(int t=0;t<n;++t)for(int j=0;j<8;++j){
        int i=(C[j]+t)%n;win[t][j]=i;at[i][j]=t;
    }
    mt19937 gen(unsigned(L(mask)^L(mask>>64)^unsigned(n*7919)));
    for(int trial=0;trial<4;++trial){
        vector<int> col(n),rank(n);
        for(int& v:col)v=1+gen()%255;
        for(int t=0;t<n;++t)rank[t]=rk(win[t],col);
        for(int step=0;step<350;++step){
            int bad[128],nb=0;
            for(int t=0;t<n;++t)if(rank[t]<8)bad[nb++]=t;
            if(!nb){
                // Independent check by enumeration of all subset XORs.
                for(auto& w:win){
                    int val[256]={};bool used[256]={};used[0]=true;
                    for(int h=1;h<256;++h){
                        val[h]=val[h&(h-1)]^col[w[__builtin_ctz(h)]];
                        assert(!used[val[h]]);used[val[h]]=true;
                    }
                }
                return 1+trial*350+step;
            }
            int t=bad[gen()%nb],candidates[8],nc=0;
            for(int i:win[t])if(rk(win[t],col,i)==rank[t])candidates[nc++]=i;
            assert(nc);
            int i=candidates[gen()%nc],loss[256]={};
            for(int b:at[i]){
                bool in[256]={};in[0]=true;int span[128]={},s=1;
                for(int j:win[b])if(j!=i && !in[col[j]]){
                    for(int k=0;k<s;++k){int v=span[k]^col[j];span[s+k]=v;in[v]=true;}
                    s*=2;
                }
                for(int k=0;k<s;++k)++loss[span[k]];
            }
            int best=9,count=0,pick=0;
            for(int x=1;x<256;++x){
                if(loss[x]<best){best=loss[x];count=0;}
                if(loss[x]==best && gen()%++count==0)pick=x;
            }
            col[i]=(gen()%49)?pick:1+gen()%255;
            for(int b:at[i])rank[b]=rk(win[b],col);
        }
    }
    return 0;
}
int worst=0;
void inspect(int n,const array<int,8>& c){
    inc(n,0);
    if(n<=27)return; // turns 1-2, 13-14 (and b<=3)
    U C=0;for(int x:c)C|=bit(x);
    if(seen[n].count(tk(C,n)))return;
    for(int a:units[n]){
        U z=0;for(int x:c)z|=bit((x*a)%n);
        seen[n].insert(tk(z,n));
    }
    inc(n,1);
    // An order-two period gives two projections to a four-point
    // quotient window; each projected compatible family has size <=16.
    if(n%2==0 && rot(C,n/2,n)==C){inc(n,2);return;}
    if(coarse(n,c)){inc(n,3);return;}
    int s=basis(n,c,C);
    if(s){inc(n,4);worst=max(worst,s);return;}
    inc(n,5);printf("OPEN %d",n);for(int x:c)printf(" %d",x);puts("");fflush(stdout);
}
int main(){
    for(int n=8;n<=128;++n)for(int a=1;a<n;++a)if(gcd(n,a)==1)units[n].push_back(a);
    int D,X[8],F[8],line=0;
    while(scanf("%d",&D)==1){
        for(int& x:X)assert(scanf("%d",&x)==1);
        for(int& f:F)assert(scanf("%d",&f)==1);
        set<pair<int,int>> cuts,params;
        for(int a=0;a<8;++a)for(int b=a;b<8;++b)
        for(int c=0;c<8;++c)for(int d=c;d<8;++d){
            int u=X[a]+X[b]-X[c]-X[d];
            if(u<=0)continue;
            int f=F[a]+F[b]-F[c]-F[d];
            cuts.insert({u,(f%D+D)%D});
        }
        // u*y + f/D = 0 in Q/Z gives exactly u rational parameters.
        for(auto [u,f]:cuts)for(int j=0;j<u;++j){
            int den=D*u,num=(j*D-f+den)%den,g=gcd(num,den);
            params.insert({num/g,den/g});
        }
        for(auto [p,q]:params){
            int N=lcm(q,D);array<int,8> c;
            for(int i=0;i<8;++i)c[i]=(F[i]*(N/D)+X[i]*p*(N/q))%N;
            int v=c[0],g=N;
            for(int& x:c){x=(x-v+N)%N;g=gcd(g,x);}
            int n=N/g;
            sort(c.begin(),c.end());
            if(adjacent_find(c.begin(),c.end())!=c.end())continue;
            for(int& x:c)x/=g;
            // Each full-rank pair relation determinant has size <= 2^7.
            assert(n<=128);
            inspect(n,c);
        }
        ++line;
    }
    assert(totals[1]==totals[2]+totals[3]+totals[4]+totals[5]);
    int maxorder=0;
    for(int n=8;n<=128;++n)if(by[n][0])maxorder=n;
    printf("lines=%d valid_specializations=%lld normalized_orders_above_27_affine_classes=%lld "
           "periodic=%lld anchored_union_bound=%lld independently_verified_codes=%lld "
           "unresolved=%lld largest_order=%d hardest_code_steps=%d\n",
           line,totals[0],totals[1],totals[2],totals[3],totals[4],totals[5],maxorder,worst);
    puts(totals[5]?"MASK_SEARCH_REQUIRED":"ALL_CYCLIC_ORDERS_c8_ALPHA_256_OPT_SURPLUS_0");
}
'''
with TemporaryDirectory() as td:
    path,exe = Path(td)/"finite8.cpp",Path(td)/"finite8"
    path.write_text(src,encoding="ascii")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(path),"-o",str(exe)],
                   check=True,timeout=30)
    text = "".join(" ".join(map(str,(D,*X,*F)))+"\n" for X,D,F in sorted(lines))
    subprocess.run([str(exe)],input=text,text=True,check=True,timeout=195)
```
