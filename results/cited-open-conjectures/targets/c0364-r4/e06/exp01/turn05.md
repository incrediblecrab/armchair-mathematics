```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import os, shutil, subprocess, tempfile

# Index-set Horn inequalities, to distinguish the still-open wall-free cases.
@lru_cache(None)
def small_lr(lam, mu, nu):
    if sum(lam)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(lam,nu)):
        return 0
    cells=[(r,c) for r in range(len(nu)) for c in range(nu[r]-1,lam[r]-1,-1)]
    grid={}
    used=[0]*len(mu)
    def visit(k):
        if k==len(cells): return 1
        r,c=cells[k]
        ans=0
        for a in range(grid.get((r-1,c),-1)+1, min(len(mu)-1,grid.get((r,c+1),len(mu)-1))+1):
            if used[a]>=mu[a] or (a and used[a]>=used[a-1]): continue
            grid[r,c]=a; used[a]+=1
            ans+=visit(k+1)
            used[a]-=1; del grid[r,c]
            if ans>=2: return 2
        return ans
    return visit(0)

horn=[]
for r in range(1,7):
    shapes=[(sum(1<<j for j in t),tuple(t[i]-i for i in reversed(range(r))))
            for t in combinations(range(7),r)]
    for i,a in shapes:
        for j,b in shapes:
            for k,c in shapes:
                if sum(c)==sum(a)+sum(b) and small_lr(a,b,c)==1: horn.append((i,j,k))
print("proper Horn inequalities by subset size",dict(Counter(i.bit_count() for i,j,k in horn)),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using P=array<int,7>; using H=array<int,36>; using R=array<int,4>; using X=array<int,15>;
using S=array<int,128>; using U=uint64_t;
struct Entry {int count=0; array<H,3> h;};
vector<R> rh; vector<int> ii; vector<array<int,3>> horn={HORN};
int id(int i,int j){return j*(j+1)/2+i;}
int slack(const H &h,const R&r){return h[r[0]]+h[r[1]]-h[r[2]]-h[r[3]];}
S ss(const P&p){S s{};for(int m=1;m<128;m++)s[m]=s[m&(m-1)]+p[__builtin_ctz(m)];return s;}
template<class T> void show(const T&t){cout<<"[";for(auto x:t)cout<<x<<",";cout<<"]";}
P l{},v{},mu{}; H h{}; int x[8][8]{},used[8]{};
unordered_map<U,Entry> fibers;
void row(int j);
void fillrow(int j,int i,int left,int upper,int already){
    if(i>j){
        if(left) return;
        int prefix=0;
        for(int t=0;t<=j;t++){
            if(t)prefix+=x[j][t];
            h[id(t,j)]=h[id(min(t,j-1),j-1)]+l[j-1]+prefix;
        }
        for(int t=1;t<=j;t++)used[t]+=x[j][t];
        row(j+1);
        for(int t=1;t<=j;t++)used[t]-=x[j][t];
        return;
    }
    int mx=left;
    if(j>1)mx=min(mx,upper-l[j-1]-already);
    if(i>1)mx=min(mx,used[i-1]-used[i]);
    if(i==7)mx=0<=mx?0:-1;
    for(int t=(i==j?left:0);t<=mx;t++){
        x[j][i]=t;
        fillrow(j,i+1,left-t,upper+(i<j?x[j-1][i]:0),already+t);
    }
}
void row(int j){
    if(j==8){
        U code=0;for(int t=1;t<=6;t++)code|=U(used[t])<<(6*(t-1));
        auto &e=fibers[code]; if(e.count<3)e.h[e.count]=h;
        if(e.count<4)++e.count;
        return;
    }
    fillrow(j,1,v[j-1]-l[j-1],j==1?0:l[j-2],0);
}
vector<P> partitions(int maxpart,bool normalized){
    vector<P> result; P p{};
    auto rec=[&](auto &&rec,int k,int hi)->void{
        if(k==7){result.push_back(p);return;}
        for(p[k]=0;p[k]<=(normalized&&k==6?0:hi);++p[k])rec(rec,k+1,p[k]);
    };
    rec(rec,0,maxpart);return result;
}
struct SignedRow{unsigned pos=0,neg=0;};
vector<SignedRow> normal;
unordered_set<U> plane;
bool pins_force_zero(U tight,int p,int q){
    unsigned pos=32767u&~((1u<<p)|(1u<<q)),neg=pos;
    // pos and neg are signs still possible, not signs already proved.
    for(;;){
        unsigned oldp=pos,oldn=neg;
        for(U m=tight;m;m&=m-1){
            auto r=normal[__builtin_ctzll(m)];
            if(!(r.pos&pos) && !(r.neg&neg)){
                neg&=~r.pos; pos&=~r.neg;
            }
        }
        if(!(pos|neg))return true;
        if(pos==oldp && neg==oldn)return false;
    }
}
set<X> exact(const H&base,int scale){
    H lo{},hi; hi.fill(scale*base[35]); array<bool,36> internal{};
    for(int k:ii)internal[k]=true;
    for(int k=0;k<36;k++)if(!internal[k])lo[k]=hi[k]=scale*base[k];
    set<X> result;
    auto rec=[&](auto&&rec,H a,H b)->void{
        for(;;){
            bool changed=false;
            for(auto r:rh){
                int z=b[r[0]]+b[r[1]]-a[r[2]]-a[r[3]];
                if(z<0)return;
                for(int t:{r[0],r[1]})if(b[t]-z>a[t]){a[t]=b[t]-z;changed=true;}
                for(int t:{r[2],r[3]})if(a[t]+z<b[t]){b[t]=a[t]+z;changed=true;}
            }
            if(!changed)break;
        }
        int k=-1;for(int t:ii)if(a[t]<b[t] && (k<0||b[t]-a[t]<b[k]-a[k]))k=t;
        if(k<0){X x;for(int t=0;t<15;t++)x[t]=a[ii[t]];result.insert(x);return;}
        for(int val=a[k];val<=b[k];val++){H aa=a,bb=b;aa[k]=bb[k]=val;rec(rec,aa,bb);}
    };
    rec(rec,lo,hi);return result;
}
set<X> sums(const Entry&e,int m){
    set<X> out;
    for(int i=0;i<=m;i++)for(int j=0;j<=m-i;j++){
        X x;for(int t=0;t<15;t++){int k=ii[t];x[t]=(m-i-j)*e.h[0][k]+i*e.h[1][k]+j*e.h[2][k];}
        out.insert(x);
    }
    return out;
}
void fail(const Entry&e){
    cout<<"CANDIDATE partitions ";show(l);show(mu);show(v);cout<<" base ";
    for(auto x:sums(e,1))show(x);cout<<endl;
    for(int m=1;m<=15;m++){
        auto got=exact(e.h[0],m),expect=sums(e,m);
        if(!includes(got.begin(),got.end(),expect.begin(),expect.end()))abort();
        for(auto g:got)if(!expect.count(g)){
            cout<<"first failure M="<<m<<" exact H="<<got.size()<<" extra=";show(g);cout<<endl;exit(0);
        }
    }
    abort();
}
int main(){
    for(int j=0;j<7;j++){
        for(int i=0;i<j;i++)rh.push_back({id(i,j),id(i+1,j+1),id(i+1,j),id(i,j+1)});
        for(int i=1;i<=j;i++){
            rh.push_back({id(i,j),id(i-1,j),id(i-1,j-1),id(i,j+1)});
            rh.push_back({id(i,j),id(i,j+1),id(i-1,j),id(i+1,j+1)});
        }
    }
    for(int j=2;j<7;j++)for(int i=1;i<j;i++)ii.push_back(id(i,j));
    for(auto r:rh){
        SignedRow sr;
        for(int k=0;k<4;k++){
            auto it=find(ii.begin(),ii.end(),r[k]);
            if(it!=ii.end())(k<2?sr.pos:sr.neg)|=1u<<(it-ii.begin());
        }normal.push_back(sr);
    }
    auto start=chrono::steady_clock::now();
    for(int width=1;width<=8;width++){
        auto lambdas=partitions(width,true),nus=partitions(width,false);
        long long pairs=0,positive=0,base3=0,noncol=0,open=0,prop=0,cached=0,enumerated=0;
        int finished=0;
        for(auto nu:nus)if(nu[0]==width){
            v=nu;auto sv=ss(v);
            for(auto lam:lambdas){
                l=lam;bool fits=true;for(int t=0;t<7;t++)if(l[t]>v[t])fits=false;
                if(!fits)continue;
                ++pairs; fibers.clear();row(1);positive+=fibers.size();
                auto sl=ss(l);
                for(const auto &[code,e]:fibers)if(e.count==3){
                    ++base3;for(int i=0;i<6;i++)mu[i]=(code>>(6*i))&63;
                    X u,w; for(int t=0;t<15;t++){
                        int k=ii[t];u[t]=e.h[1][k]-e.h[0][k];w[t]=e.h[2][k]-e.h[0][k];
                    }
                    int gcdmin=0;vector<pair<int,int>> pivots;
                    for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
                        int det=u[i]*w[j]-u[j]*w[i];
                        if(det){pivots.emplace_back(i,j);gcdmin=gcd(gcdmin,abs(det));}
                    }
                    if(!gcdmin)continue;
                    if(gcdmin!=1)abort();
                    ++noncol;auto sm=ss(mu);bool interior=true;
                    for(auto [i,j,k]:horn){
                        int g=sl[i]+sm[j]-sv[k];if(g<0)abort();
                        if(!g){interior=false;break;}
                    }
                    open+=interior;
                    U tight=0; unsigned edges=0;
                    for(int r=0;r<63;r++){
                        int a=slack(e.h[0],rh[r]),b=slack(e.h[1],rh[r]),c=slack(e.h[2],rh[r]);
                        if(min({a,b,c})<0)abort();
                        if(!(a|b|c))tight|=U(1)<<r;
                        if(!b&&!c&&a)edges|=1;
                        if(!a&&!c&&b)edges|=2;
                        if(!a&&!b&&c)edges|=4;
                    }
                    if(edges==7 && plane.count(tight)){++cached;continue;}
                    bool fixed=false;
                    if(edges==7)for(auto [p,q]:pivots)if(pins_force_zero(tight,p,q)){fixed=true;break;}
                    if(fixed)++prop;
                    else{
                        ++enumerated;
                        auto expect=sums(e,15),got=exact(e.h[0],15);
                        if(got!=expect)fail(e);
                        if(expect.size()!=136||edges!=7)abort();
                    }
                    // If all 136 sums exhaust scale 15, the degree bound
                    // and lifting force P=T. Thus the cone at its centroid,
                    // specified by 'tight' alone, is its two-dimensional plane.
                    plane.insert(tight);
                }
            }
            ++finished;
            if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240){
                cout<<"partial width "<<width<<" finished nu "<<finished<<" noncol "<<noncol
                    <<" off-Horn "<<open<<" positive "<<positive<<" no outside"<<endl;return 0;
            }
        }
        cout<<"COMPLETE nu1="<<width<<" skew_pairs="<<pairs<<" positive_ordered_triples="<<positive
            <<" base3="<<base3<<" noncol="<<noncol<<" noncol_off_proper_Horn="<<open
            <<" new_plane_propagation="<<prop<<" reused_plane="<<cached<<" explicit_15="<<enumerated
            <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
'''
compiler=shutil.which("g++") or shutil.which("clang++")
assert compiler, "C++ compiler unavailable"
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"hive.cpp")
    with open(path,"w") as f:
        f.write(src.replace("HORN",",".join("{%d,%d,%d}"%t for t in horn)))
    binary=os.path.join(td,"hive")
    subprocess.run([compiler,"-std=c++17","-O3",path,"-o",binary],check=True)
    subprocess.run([binary],check=True,timeout=265)
```
