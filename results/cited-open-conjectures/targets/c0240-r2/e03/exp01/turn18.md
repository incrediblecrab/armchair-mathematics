```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from math import gcd
import shutil
import subprocess

# Test every prime order for c=9. If the largest nonzero overlap L<=5,
# the multi-witness incidence bound closes the case independently of n.
from math import comb
bounds = [(r, 1+r*sum(min(comb(9,k),72*comb(5,k)//(5*(r-1)))
                      for k in range(1,6))) for r in range(2,6)]
assert all(u<=512 for _,u in bounds)
print("c9 L<=5 bounds",bounds,"r>5 bound",74,flush=True)

# Otherwise a maximizing nonzero step generates the prime-order group.
# Make it 1. Its >=6 directed edges leave at most three paths in C.
# Translate the starts to 0,x,y and enumerate the path lengths.
def parts(n,k,lo=1):
    if not k:
        if not n:
            yield ()
        return
    for j in range(lo,n//k+1):
        for p in parts(n-j,k-1,j):
            yield (j,)+p

# A point has coordinates u*x+v*y+w*z with z=1. Every triple-sum
# relation row is the sum of three single differences. Compute an
# exact integer upper bound for every minor of up to three such rows.
# Include coordinate rows, especially the condition z != 0.
def minor_bound(lengths):
    pts = [(int(j==1),int(j==2),h) for j,l in enumerate(lengths) for h in range(l)]
    rows = {tuple(a-b for a,b in zip(p,q)) for p,q in combinations(pts,2)}
    rows.update(((1,0,0),(0,1,0),(0,0,1)))
    m1 = max(abs(x) for v in rows for x in v)
    def cross(a,b):
        return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
    cp = {cross(a,b) for a,b in combinations(rows,2)}
    m2 = max(abs(x) for v in cp for x in v)
    m3 = max(abs(sum(x*y for x,y in zip(v,r))) for v in cp for r in rows)
    return max(3*m1,9*m2,27*m3)

shapes = [(p,minor_bound(p)) for k in (1,2,3) for p in parts(9,k)]
assert all(h<1009 for p,h in shapes)
print("path lengths and exceptional prime cutoffs",shapes,flush=True)

# For p above the cutoff all row ranks agree with those mod Q=1009.
# In the kernel of all TRUE ternary equalities, avoid z=0 and every
# FALSE pair-sum equality. These are proper hyperplanes (the original
# point avoids them), at most 1+choose(45,2)=991 < Q. Rescale to z=1.
# This gives an injection of the anchored coordinates c_i-c_j, preserving
# every compatibility: a window through a point c_i-c_j has shift
# c_i-c_j-c_k; equality of two such shifts is a true ternary equality.
# Consequently an upper bound at Q transfers even if new triple sums
# there happen to coincide. No binary code itself is assumed to transfer.

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using P=array<int,3>; using C9=array<int,9>; using U=__uint128_t;
struct Hash{size_t operator()(U x)const{return uint64_t(x)^(uint64_t(x>>64)*11400714819323198485ull);}};
int pc(int x){return __builtin_popcount(x);}
int lo(int x){return __builtin_ctz(x);}
int mod(int x,int n){x%=n;return x<0?x+n:x;}
bool prime(int p){if(p<2)return false;for(int i=2;i*i<=p;++i)if(p%i==0)return false;return true;}
bool coarse(int n,const C9& c){
    int id[1009];fill(id,id+n,-1);int next=0;
    U a[9][512],W[9];
    for(int j=0;j<9;++j){
        U b[9];for(int i=0;i<9;++i){
            int z=mod(c[i]-c[j],n);if(id[z]<0)id[z]=next++;
            b[i]=U(1)<<id[z];
        }
        a[j][0]=0;
        for(int h=1;h<512;++h)a[j][h]=a[j][h&(h-1)]|b[lo(h)];
        W[j]=a[j][511];
    }
    assert(next<=73);
    int s[512]={},cnt[10]={1};
    for(int h=1;h<512;++h){
        U H=a[lo(h)][h];
        for(int j=0;j<9;++j)if(!(H&~W[j]))s[h]|=1<<j;
        if(pc(s[h])>=2)++cnt[pc(h)];
    }
    for(int k=1;k<=9;++k)cnt[k]+=cnt[k-1];
    // All r root windows share at least the 2^k subholes of the root.
    for(int h=1;h<512;++h){
        int k=pc(h),r=pc(s[h]),u=1<<k;
        if(r<2 || u+r*(cnt[k]-u)<=512)continue;
        unordered_set<U,Hash>A;A.insert(0);
        for(int ts=s[h];ts;ts&=ts-1){
            auto& v=a[lo(ts)];
            for(int y=1;y<512;++y)if(pc(y)<=k && pc(s[y])>=2)A.insert(v[y]);
            if(A.size()>512)return false;
        }
    }
    return true;
}
bool code(int n,const C9& c){
    vector<array<int,9>>win(n),at(n);
    unsigned seed=n;for(int i:c)seed=seed*31+i;
    mt19937 gen(seed);
    for(int t=0;t<n;++t)for(int j=0;j<9;++j){
        int i=(c[j]+t)%n;win[t][j]=i;at[i][j]=t;
    }
    vector<int> col(n),r(n);
    auto rank=[&](int t,int skip){
        int piv[9]={},d=0;
        for(int i:win[t])if(i!=skip){
            int x=col[i];
            while(x){int k=lo(x);if(piv[k])x^=piv[k];else{piv[k]=x;++d;break;}}
        }return d;
    };
    for(int z=0;z<3;++z){
        for(int&x:col)x=1+gen()%511;
        for(int t=0;t<n;++t)r[t]=rank(t,-1);
        for(int step=0;step<6*n+100;++step){
            int bad[1009],num=0;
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
int main(){
    int k,cut;
    long long all[6]={};
    while(scanf("%d%d",&k,&cut)==2){
        vector<P> a;
        for(int j=0;j<k;++j){int l;assert(scanf("%d",&l)==1);
            for(int w=0;w<l;++w)a.push_back({int(j==1),int(j==2),w});
        }
        assert(a.size()==9);
        set<P> forms;
        for(int i=0;i<9;++i)for(int j=i;j<9;++j)for(int h=j;h<9;++h){
            P p;for(int f=0;f<3;++f)p[f]=a[i][f]+a[j][f]+a[h][f];forms.insert(p);
        }
        set<P> rows;
        for(P u:forms)for(P v:forms)if(u<v)rows.insert({u[0]-v[0],u[1]-v[1],u[2]-v[2]});
        unordered_map<string,bool> pairs;
        unordered_set<string> tri;
        long long ct[6]={};
        for(int n=11;n<=1009;++n){
            if((n>cut && n!=1009)||!prime(n))continue;
            vector<int> inv(n);inv[1]=1;
            for(int j=2;j<n;++j)inv[j]=n-(long long)(n/j)*inv[n%j]%n;
            set<P> lines;
            for(auto [u,v,w]:rows){
                u=mod(u,n);v=mod(v,n);w=mod(w,n);
                if(!u && !v)continue;
                int f=inv[u?u:v];lines.insert({u*f%n,v*f%n,w*f%n});
            }
            vector<unsigned short> count(n*n);
            auto each=[&](P l,auto fun){
                auto [u,v,w]=l;
                for(int j=0;j<n;++j){
                    int x=v?j:mod(-w,n),y=v?mod((-w-u*x)*inv[v],n):j;
                    fun(x*n+y);
                }
            };
            for(P l:lines)each(l,[&](int j){++count[j];});
            auto inspect=[&](int pos){
                C9 c;
                for(int i=0;i<9;++i)c[i]=(a[i][0]*(pos/n)+a[i][1]*(pos%n)+a[i][2])%n;
                C9 sorted=c;sort(sorted.begin(),sorted.end());
                if(adjacent_find(sorted.begin(),sorted.end())!=sorted.end())return;
                ++ct[0];
                int lab[1009];fill(lab,lab+n,-1);int num=0;
                string ps;ps.reserve(45);
                for(int i=0;i<9;++i)for(int j=i;j<9;++j){
                    int z=(c[i]+c[j])%n;if(lab[z]<0)lab[z]=num++;ps+=char(lab[z]);
                }
                auto it=pairs.find(ps);
                if(it==pairs.end())it=pairs.emplace(ps,coarse(n,c)).first;
                if(it->second)return;
                fill(lab,lab+n,-1);num=0;string ts;ts.reserve(165);
                for(int i=0;i<9;++i)for(int j=i;j<9;++j)for(int h=j;h<9;++h){
                    int z=(c[i]+c[j]+c[h])%n;if(lab[z]<0)lab[z]=num++;ts+=char(lab[z]);
                }
                if(!tri.insert(ts).second)return;
                if(n<=27){++ct[3];return;}
                if(code(n,c)){++ct[4];return;}
                ++ct[5];printf("OPEN n=%d C=",n);for(int x:c)printf(" %d",x);puts("");fflush(stdout);
            };
            // Intersections, one ordinary point on each line, and one
            // point outside all lines exhaust all ternary signatures.
            bool generic=false;
            for(int i=0;i<n*n;++i)
                if(count[i]>=2 || (!count[i]&&!generic)){
                    if(!count[i])generic=true;
                    inspect(i);
                }
            for(P l:lines){
                bool done=false;
                each(l,[&](int i){if(count[i]==1&&!done){done=true;inspect(i);}});
            }
        }
        ct[1]=pairs.size();ct[2]=tri.size();assert(ct[2]==ct[3]+ct[4]+ct[5]);
        printf("shape");for(auto p:a)if(!p[2])printf(" |");else printf(".");
        printf(" counts");for(int i=0;i<6;++i){all[i]+=ct[i];printf(" %lld",ct[i]);}
        puts("");fflush(stdout);
    }
    printf("TOTAL placements pair_patterns surviving_ternary_patterns previous_order_bounds verified_bases unresolved:");
    for(long long z:all)printf(" %lld",z);puts("");
    puts(all[5]?"MASK_SEARCH_REQUIRED":"ALL_PRIME_ORDERS_c9_ALPHA_512_OPT_SURPLUS_0");
}
'''
with TemporaryDirectory() as td:
    path, exe = Path(td)/"prime9.cpp", Path(td)/"prime9"
    path.write_text(src,encoding="ascii")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(path),"-o",str(exe)],
                   check=True,timeout=35)
    inputs = "".join(" ".join(map(str,(len(p),h,*p)))+"\n" for p,h in shapes)
    subprocess.run([str(exe)],input=inputs,text=True,check=True,timeout=235)
```
