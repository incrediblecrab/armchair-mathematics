```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Continue the same four-offset join, now with an explicit modulus ceiling.
# Put r=Ez, A=B(W-B), and U=(2x+D)/D. Then
# W U = A m/r + W-2B-r/m, with 0<r/m<1.
# For w>=28 the minimum-block inequality gives (8w-221)U <= 56w.
# Also U <= w*Q/D^2, and q >= (kc)^2 z A m^3/(2g E W^2).
# These give cheap upper bounds for m before entering the arithmetic stream.
src = r"""
#include <bits/stdc++.h>
using namespace std;
using L=int64_t; using Z=__int128_t;
constexpr L Q=100000000000000LL, OLD=116400000;
constexpr int BASE=960000, STEP=50000;
L icbrt(Z a){
    L v=cbrtl((long double)a);
    while(Z(v)*v*v>a)--v;
    while(Z(v+1)*(v+1)*(v+1)<=a)++v;
    return v;
}
L isqrt0(Z a){
    L v=sqrtl((long double)a);
    while(Z(v)*v>a)--v;
    while(Z(v+1)*(v+1)<=a)++v;
    return v;
}
L square(Z a){
    static const uint64_t mask=[](){uint64_t t=0;for(int i=0;i<64;i++)t|=1ULL<<(i*i%64);return t;}();
    if(a<0||!(mask>>(int(a&63))&1))return -1;
    L v=isqrt0(a);return Z(v)*v==a?v:-1;
}
string dec(Z x){if(x<0)return "-"+dec(-x);string s;do{s+=char(48+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
struct C{int w,g,B,W,E,rest,inv,kc,c;};
vector<C> cfg[52];
vector<int> primes;
void init(){
    for(int p=2;p*p<=19000000;p++){
        bool ok=true;for(int d:primes){if(d*d>p)break;if(p%d==0){ok=false;break;}}
        if(ok)primes.push_back(p);
    }
    for(int w=3;w<=51;w++)for(int b=1;b<w;b++){
        int g=gcd(w,b),W=w/g,B=b/g,A=B*(W-B),K=W*A,inv=1;
        while((B*inv+1)%W)++inv;
        auto add=[&](int E){
            for(int k=1;k*k<=g;k++)if(g%(k*k)==0)
                for(int c:{1,2})cfg[w].push_back({w,g,B,W,E,K/E,inv,k*c,c});
        };
        for(int e=1;e*e<=K;e++)if(K%e==0){add(e);if(e*e!=K)add(K/e);}
    }
}
bool enough(L q,int D,int i){
    if(q<=1536)return true;
    int e=__builtin_ctzll(q),n=e>=3?2:e==2;
    L t=q>>e;
    auto strip=[&](int p){if(t%p==0){++n;do t/=p;while(t%p==0);}};
    for(int d:{D,i,D-i}){
        for(int p:primes){
            if(p*p>d)break;
            if(d%p==0){strip(p);do d/=p;while(d%p==0);}
        }
        if(d>1)strip(d);
    }
    assert(t==1);return n>=5;
}
L endpoints=0,quads=0,maxq=0;
set<L> mods;
struct Best{int n=0;L q=0;Z a=0;};
Best best;
void test(L q,L x,int D,int w,int count){
    ++endpoints;quads+=L(count)*(count-1)/2;mods.insert(q);maxq=max(maxq,q);
    int low=w-221,P[445]={};L roots[445];
    for(int s=low;s<=221;s++){
        int j=s-low;roots[j]=square(Z(x)*x+Z(s)*q);P[j+1]=P[j]+(roots[j]>=0);
    }
    for(int s=low;s<=0;s++){
        int j=s-low,n=P[j+222]-P[j];
        if(n>best.n)best={n,q,Z(x)*x+Z(s)*q};
        if(n>=25){
            cout<<"WIN N=222 q="<<q<<" a="<<dec(Z(x)*x+Z(s)*q)<<" index:root";
            for(int h=0;h<222;h++)if(roots[j+h]>=0)cout<<" "<<h<<":"<<roots[j+h];
            cout<<endl;exit(0);
        }
    }
}
using Pair=pair<L,int>;
void block(int lo,int hi){
    vector<vector<Pair>> rows(hi-lo+1);vector<int> active;
    for(int w=3;w<=51;w++){
        // Safe rounded-up bound for U throughout this slab.
        L den=L(lo)*lo,umax=(w*Q+den-1)/den;
        if(w>=28)umax=min<L>(umax,(56*w+8*w-222)/(8*w-221));
        if(221*umax<64*w)continue;
        for(auto f:cfg[w]){
            auto [unused,g,B,W,E,rest,inv,kc,c]=f;
            int A=B*(W-B);
            Z cubenum=2*Z(g)*E*W*W*Q;
            L alpha=W*umax+2*B-W+1;
            if(alpha<=0)continue;
            for(int z=1;L(kc)*g*E*z*z<hi;z++){
                int st=kc*z,r=E*z;
                int m0=max(g*r+1,(lo+st-1)/st);
                L m1=min<L>(hi/st, L(r)*alpha/A);
                if(m0>m1 || gcd(z,rest)!=1)continue;
                L cubeden=L(kc)*kc*z*A;
                if(Z(m0)*m0*m0*cubeden>cubenum)continue;
                if(Z(m1)*m1*m1*cubeden>cubenum)m1=icbrt(cubenum/cubeden);
                int m=m0+(inv*(r%W)%W-m0%W+W)%W;
                for(int n=(B*m+r)/W;m<=m1;m+=W,n+=B){
                    int D=st*m;
                    L F=L(B)*m*m-L(W)*n*n;
                    if(F<0)continue;
                    L f0=F/E;
                    if((f0&1)!=(c==2))continue;
                    L x=L(kc/c)*(c==2?f0:f0/2),T=2*x+D;
                    if(T>w*Q/D || 221*T<64LL*w*D)continue;
                    int j=min<L>(7,x/D);
                    if((8*w-221)*T>(16*j-56)*L(w)*D)continue;
                    auto &v=rows[D-lo];if(v.empty())active.push_back(D);
                    v.emplace_back(x,st*n);
                }
            }
        }
        for(int D:active){
            auto &v=rows[D-lo];
            if(v.size()>1){
                sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
                for(size_t l=0,h;l<v.size();l=h){
                    L x=v[l].first;
                    for(h=l+1;h<v.size()&&v[h].first==x;h++);
                    if(h-l<2)continue;
                    L num=L(D)*(2*x+D);if(num%w)continue;
                    L q=num/w;
                    if(gcd(q,x)!=1 || !enough(q,D,v[l].second))continue;
                    for(size_t t=l;t<h;t++){int i=v[t].second;assert(Z(i)*(2*x+i)%q==0);}
                    test(q,x,D,w,int(h-l));
                }
            }
            v.clear();
        }
        active.clear();
    }
}
void out(int H){
    cout<<"completed_D="<<H<<" contiguous_q="<<min<L>(Q,64LL*H*H/221)
        <<" new_endpoint_seeds="<<endpoints<<" new_quadruples="<<quads
        <<" distinct_q_in_extension="<<mods.size()<<" maxq_in_extension="<<maxq
        <<" best_in_extension="<<best.n<<" q="<<best.q<<" a="<<dec(best.a)<<endl;
}
int main(){
    init();
    block(3,160);assert(endpoints==167 && mods.size()==103 && best.n==24);
    endpoints=quads=maxq=0; mods.clear();best={};
    // BASE was printed as fully completed, independently of the truncated tail.
    int goal=isqrt0(221*Z(Q)/64)+1;
    auto tic=chrono::steady_clock::now();
    for(int lo=BASE+1;lo<=goal;){
        int hi=min(goal,lo+STEP-1);
        block(lo,hi);lo=hi+1;
        bool stop=chrono::duration<double>(chrono::steady_clock::now()-tic).count()>217;
        if((hi-BASE)%(10*STEP)==0 || hi==goal || stop)out(hi);
        if(stop)break;
    }
}
"""
with TemporaryDirectory() as d:
    exe = str(Path(d)/"bounded_join")
    subprocess.run(["g++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
