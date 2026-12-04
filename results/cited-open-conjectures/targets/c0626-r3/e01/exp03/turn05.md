```python
import math
import os
import shutil
import subprocess
import tempfile

def profiles(q, mixed):
    n, m = (12, 4) if mixed else (14, 0)
    L = 10*q - (1 if mixed else 5)
    R = n*(q-1) + 2*m - L
    return sum((-1)**(i+j)*math.comb(n,i)*math.comb(m,j)*
               math.comb(R-i*q-3*j+n+m-1,n+m-1)
               for i in range(n+1) for j in range(m+1) if i*q+3*j<=R)

for q in (9,27,81):
    print("q",q,"ordered multiplicity profiles, mixed / two:",
          profiles(q,True),profiles(q,False),flush=True)

# Generate relations using the most constrained one or two directions as
# parameters instead of always using the named diagonals. In particular,
# setting a basis count to zero no longer makes a narrow relation hard to find.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <stdexcept>
using namespace std;
using V=array<int,16>;
using Clock=chrono::steady_clock;
int q,h,L,K,md[8],wt[]={1,2,4,5,7,1,-1};
int a[]={1,-1,2,-2,3,0}, sgn[]={-1,-1,-1,-1,-1,1};
bool mix;
long long boxes,closures,brute;
Clock::time_point deadline;
mt19937 rng;
V answer;
int mod(long long a,int m){return (a%m+m)%m;}
int inv(int a,int m){
    int r=m,n=mod(a,m),s=0,t=1;
    while(n){int k=r/n,z=r-k*n;r=n;n=z;z=s-k*t;s=t;t=z;}
    return mod(s,m);
}
int sum(const V& v){return accumulate(v.begin(),v.begin()+2*h,0);}
void clockcheck(){if(Clock::now()>deadline)throw runtime_error("time");}

// For a residue tuple test every feasible lift, pruning by independent
// lower bounds on the remaining l1 norm and remaining distance.
struct Lift {
    int b[8][2],nl[8],sl[9],sd[9],D;
    const V &p,&delta;
    V &out;
    Lift(const V& p,const V& delta,int D,V& out):D(D),p(p),delta(delta),out(out){}
    bool rec(int j,int l,int d){
        if(l+sl[j]>K || d+sd[j]>D)return false;
        if(j==h)return (l%2)==(K%2);
        for(int k=0;k<nl[j];k++){
            int v=b[j][k];out[j]=v;
            if(rec(j+1,l+abs(v),d+abs(v-delta[j])))return true;
        }
        return false;
    }
    bool check(int t,int u){
        for(int j=0;j<h;j++){
            int v=mix?(j==7?t:-wt[j]*t):
                  (j==6?u:sgn[j]*(t+a[j]*u));
            int r=mod(v,md[j]),n=0;
            if(r<=p[j])b[j][n++]=r;
            if(r && md[j]-r<=p[h+j])b[j][n++]=r-md[j];
            if(!(nl[j]=n))return false;
            if(n==2 && abs(b[j][1]-delta[j])<abs(b[j][0]-delta[j]))
                swap(b[j][0],b[j][1]);
        }
        sl[h]=sd[h]=0;
        for(int j=h-1;j>=0;j--){
            int z=b[j][0],v=b[j][nl[j]-1];
            sl[j]=sl[j+1]+min(abs(z),abs(v));
            sd[j]=sd[j+1]+min(abs(z-delta[j]),abs(v-delta[j]));
        }
        return rec(0,0,0);
    }
};
bool findrow(const V& p,const V& delta,int D,V& out,bool full){
    if(D<0)return false;
    int ids[8],n=0;
    for(int j=0;j<h;j++)if(md[j]==q)ids[n++]=j;
    sort(ids,ids+n,[&](int i,int j){return p[i]+p[h+i]<p[j]+p[h+j];});
    int i=ids[0],j=ids[1];
    if(!mix && i==6)swap(i,j);
    int coef=mix?(i==7?1:-wt[i]):(j==6?1:a[i]-a[j]);
    int g=gcd(coef,q),m=q/g,iv=inv(coef/g,m);
    Lift lift(p,delta,D,out);
    auto test=[&](int x,int y){
        if(mix)return lift.check(mod(1LL*x*iv,q),0);
        if(j==6)return lift.check(mod(sgn[i]*x-a[i]*y,q),mod(y,q));
        int b=sgn[i]*x-sgn[j]*y;
        if(b%g)return false;
        int u=mod(1LL*(b/g)*iv,m);
        for(;u<q;u+=m)
            if(lift.check(mod(sgn[i]*x-a[i]*u,q),u))return true;
        return false;
    };
    if(full){
        int nx=min(q,1+p[i]+p[h+i]),ny=mix?1:min(q,1+p[j]+p[h+j]);
        for(int ix=0;ix<nx;ix++){
            if(ix%8==0)clockcheck();
            for(int iy=0;iy<ny;iy++)
                if(test(ix-p[h+i],iy-p[h+j]))return true;
        }
    }else{
        static const int z[]={0,1,-1,2,-2,3,-3,4,-4};
        for(int k=0;k<40;k++){
            auto pick=[&](int c,int v){
                if(v>=0)return clamp(v<9?z[v]:v==9?p[c]:-p[h+c],-p[h+c],p[c]);
                return uniform_int_distribution<int>(-p[h+c],p[c])(rng);
            };
            int x=pick(i,mix && k<11?k:k<9?k%3:-1);
            int y=mix?0:pick(j,k<9?k/3:-1);
            if(test(x,y))return true;
        }
    }
    return false;
}
bool visit(V lo,V U,int depth){
    ++boxes;clockcheck();
    if(depth>900)throw runtime_error("depth");
    int spare=L-sum(lo);
    if(spare<0)return false;
    for(int j=0;j<2*h;j++)U[j]=min(U[j],lo[j]+spare);
    int R=sum(U)-L;
    if(R<0)return false;
    for(int j=0;j<2*h;j++){
        lo[j]=max(lo[j],U[j]-R);
        if(lo[j]>U[j])return false;
    }
    if(sum(lo)>L)return false;
    V delta{},best{},p{},dp{},d{};
    for(int j=0;j<h;j++)delta[j]=U[j]-U[j+h];
    double score=1e90;
    auto propose=[&](bool robust){
        V w{};
        int k=K;
        for(int j=0;j<h;j++){
            w[j]=max(d[j],0);w[j+h]=max(-d[j],0);k-=abs(d[j]);
        }
        if(k<0 || k%2)abort();
        k/=2;
        if(!robust){
            // Spend guaranteed pairs first, then use as few other axes as possible.
            for(int phase=0;phase<2 && k;phase++){
                int ids[8],room[8];
                for(int j=0;j<h;j++){
                    ids[j]=j;
                    auto &v=phase?p:lo;
                    room[j]=max(0,min(v[j]-w[j],v[j+h]-w[j+h]));
                }
                sort(ids,ids+h,[&](int i,int j){return room[i]>room[j];});
                for(int z=0;z<h && k;z++){
                    int j=ids[z],v=min(k,room[j]);
                    w[j]+=v;w[j+h]+=v;k-=v;
                }
            }
            if(k || sum(w)!=K)abort();
        }
        double val=0;
        for(int j=0;j<2*h;j++){
            if(w[j]>U[j])abort();
            if(w[j]>lo[j])val+=exp2(-12.0*(U[j]-w[j]+1)/q);
        }
        if(val<score){score=val;best=w;}
    };
    for(int margin:{q,q/2,q/3,q/5,q/9,q/18,0}){
        for(int j=0;j<2*h;j++)p[j]=max(lo[j],U[j]-margin);
        if(findrow(p,delta,L-R-K,d,false))propose(true);
        if(score==0)break;
        for(int j=0;j<h;j++)dp[j]=p[j]-p[h+j];
        if(findrow(p,dp,sum(p)-K,d,false))propose(false);
        if(score<0.042)break;
    }
    if(score>1e80){
        ++brute;
        p=U;
        if(findrow(U,delta,sum(U)-K,d,true))propose(false);
        else{
            answer=U;
            for(int j=0;j<2*h;j++){
                int v=min(R,answer[j]-lo[j]);
                answer[j]-=v;R-=v;
            }
            if(R || sum(answer)!=L)abort();
            return true;
        }
    }
    int ids[16],n=0;
    for(int j=0;j<2*h;j++)if(best[j]>lo[j])ids[n++]=j;
    if(!n)++closures;
    sort(ids,ids+n,[&](int i,int j){return U[i]-best[i]<U[j]-best[j];});
    // If the requirements hold, either the concrete K terms fit, or
    // top(P)>=top(U)-2R>=K and the required imbalance still fits.
    for(int z=0;z<n;z++){
        int j=ids[z];V v=U;v[j]=best[j]-1;
        if(visit(lo,v,depth+1))return true;
        lo[j]=best[j];
        if(sum(lo)>L)break;
    }
    return false;
}
void run(bool mixed,int Q,int seconds){
    q=Q;mix=mixed;h=mix?8:7;K=5*q;L=10*q-(mix?1:5);
    rng.seed(12345);boxes=closures=brute=0;
    deadline=Clock::now()+chrono::seconds(seconds);
    V cap{},lo{};
    for(int i=0;i<h;i++){
        md[i]=(mix && (i==5 || i==6))?3:q;
        cap[i]=cap[h+i]=md[i]-1;
    }
    printf("%s q=%d ",mix?"mixed":"two",q);fflush(stdout);
    try{
        if(visit(lo,cap,0)){
            // Independent complete test in the original diagonal parameters.
            long long hits=0;
            V d{},delta{};
            for(int j=0;j<h;j++)delta[j]=answer[j]-answer[h+j];
            Lift test(answer,delta,L-K,d);
            for(int t=0;t<q;t++)for(int u=0;u<(mix?1:q);u++)hits+=test.check(t,u);
            printf("CANDIDATE A then B:");
            for(int j=0;j<2*h;j++)printf(" %d",answer[j]);
            printf(" covering diagonal residue tuples=%lld",hits);
            if(hits)abort();
        }else printf("EXHAUSTIVE no avoiding profile");
    }catch(const runtime_error& e){printf("INCOMPLETE %s",e.what());}
    printf(" boxes=%lld direct_closures=%lld full_scans=%lld\n",boxes,closures,brute);
    fflush(stdout);
}
int main(){
    for(int q:{81,243,729,2187,6561,19683})run(true,q,12);
    run(false,81,48);run(false,243,52);run(false,729,52);run(false,2187,42);
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory() as td:
        exe = os.path.join(td,"interval_cover")
        subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                       input=src,text=True,check=True)
        subprocess.run([exe],check=True)
else:
    print("No C++ compiler for the accelerated interval search.")
```
