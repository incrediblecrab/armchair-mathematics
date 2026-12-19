```python
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

Q = 10**14
print("modulus ceiling:", Q, "last necessary D:", isqrt(221*Q//64), flush=True)

src = r"""
#include <bits/stdc++.h>
using namespace std;
using L=int64_t; using Z=__int128_t;
constexpr L Q=100000000000000LL, S=1024;
constexpr int BASE=10060000;
struct C {int g,B,W,E,rest,inv,kc,c;};
vector<C> cfg[52];
vector<int> primes;
void init(int goal){
    for(int p=2;p*p<=goal;p++){
        bool prime=true;
        for(int d:primes){if(d*d>p)break;if(p%d==0){prime=false;break;}}
        if(prime)primes.push_back(p);
    }
    for(int w=3;w<=51;w++)for(int b=1;b<w;b++){
        int g=gcd(b,w),B=b/g,W=w/g,K=W*B*(W-B),inv=1;
        while((B*inv+1)%W)++inv;
        auto add=[&](int E){
            for(int k=1;k*k<=g;k++)if(g%(k*k)==0)
                for(int c:{1,2})cfg[w].push_back({g,B,W,E,K/E,inv,k*c,c});
        };
        for(int e=1;e*e<=K;e++)if(K%e==0){add(e);if(e*e!=K)add(K/e);}
    }
}
L iroot(Z n){
    L v=sqrtl((long double)n);
    while(Z(v)*v>n)--v;
    while(Z(v+1)*(v+1)<=n)++v;
    return v;
}
L square(Z n){
    static const uint64_t mask=[](){uint64_t t=0;for(int i=0;i<64;i++)t|=1ULL<<(i*i%64);return t;}();
    if(n<0||!(mask>>(int(n&63))&1))return -1;
    L r=iroot(n);return Z(r)*r==n?r:-1;
}
string dec(Z n){
    if(n<0)return "-"+dec(-n);
    string s;do{s+=char(48+n%10);n/=10;}while(n);
    reverse(s.begin(),s.end());return s;
}
bool enough(L q,int D,int i){
    int e=__builtin_ctzll(q),bits=e>=3?2:e==2;
    L t=q>>e;
    auto strip=[&](int p){if(t%p==0){++bits;do t/=p;while(t%p==0);}};
    for(int d:{D,i,D-i}){
        for(int p:primes){
            if(p*p>d)break;
            if(d%p==0){strip(p);do d/=p;while(d%p==0);}
        }
        if(d>1)strip(d);
    }
    assert(t==1);return bits>=5;
}
struct Record{int n=0,D=0,w=0;L q=0,x=0;Z a=0;};
struct Stats{L seeds=0,quads=0,windows=0;set<L> mods;Record best;};
void test(Stats& t,L x,int D,int w,L q,int cnt){
    ++t.seeds;t.quads+=L(cnt)*(cnt-1)/2;t.mods.insert(q);
    int low=w-221,P[445]={};
    for(int k=low;k<=221;k++){int j=k-low;P[j+1]=P[j]+(square(Z(x)*x+Z(k)*q)>=0);}
    for(int s=low;s<=0;s++){
        int j=s-low,h=P[j+222]-P[j];++t.windows;
        if(h>t.best.n)t.best={h,D,w,q,x,Z(x)*x+Z(s)*q};
        if(h>=25){
            Z a=Z(x)*x+Z(s)*q;
            cout<<"WIN N=222 q="<<q<<" a="<<dec(a)<<" index:root";
            for(int k=0;k<222;k++){L y=square(a+Z(k)*q);if(y>=0)cout<<" "<<k<<":"<<y;}
            cout<<endl;exit(0);
        }
    }
}
// Outward-rounded bounds on U=(2x+D)/D.  If j minimum-sized
// three-gap blocks fit to the left, (8w-221)U <= (16j-56)w.
vector<pair<L,L>> ranges(int w,int lo){
    L globalHi=L((Z(S)*w*Q)/(L(lo)*lo))+1;
    vector<pair<L,L>> ans;
    for(int j=0;j<=7;j++){
        L low=max<L>(S*(2*j+1),S*64*w/221);
        L high=j==7?globalHi:min<L>(globalHi,S*(2*j+3));
        L p=8*w-221,h=(16*j-56)*w;
        if(p>0){if(h<=0)continue;high=min(high,(S*h+p-1)/p);}
        if(p<0 && h<0)low=max(low,S*(-h)/(-p));
        if(low>high)continue;
        if(!ans.empty() && low<=ans.back().second+1)ans.back().second=max(ans.back().second,high);
        else ans.emplace_back(low,high);
    }
    return ans;
}
using Pair=pair<L,int>;
void block(int lo,int hi,Stats& stats){
    vector<vector<Pair>> rows(hi-lo+1);vector<int> active;
    for(int w=3;w<=51;w++){
        for(auto [ul,uh]:ranges(w,lo))for(auto f:cfg[w]){
            auto [g,B,W,E,rest,inv,kc,c]=f;
            // Wu = A*m/r + W-2B-r/m,  0<r/m<1,  r=Ez.
            L den=S*B*(W-B),al=max<L>(0,W*ul+(2*B-W)*S),ah=W*uh+(2*B-W+1)*S;
            if(ah<=0)continue;
            // lo <= kc*z*m <= kc*E*z^2*ah/den.
            int z0=max<L>(1,iroot((Z(lo)*den)/(L(kc)*E*ah)));
            for(int z=z0;L(kc)*g*E*z*z<hi;z++){
                int st=kc*z,r=E*z;
                int m0=max<L>(max(g*r+1,(lo+st-1)/st),L(r)*al/den);
                int m1=min<L>(hi/st,L(r)*ah/den);
                if(m0>m1||gcd(z,rest)!=1)continue;
                int m=m0+(inv*(r%W)%W-m0%W+W)%W;
                for(int n=(B*m+r)/W;m<=m1;m+=W,n+=B){
                    L F=L(B)*m*m-L(W)*n*n;
                    if(F<0)continue;
                    assert(F%E==0);
                    L f0=F/E;
                    if((f0&1)!=(c==2))continue;
                    int D=st*m;
                    L x=L(kc/c)*(c==2?f0:f0/2),T=2*x+D;
                    if(T>w*Q/D || 221*T<64LL*w*D || S*T<ul*D || S*T>uh*D)continue;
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
                    if(gcd(q,x)!=1||!enough(q,D,v[l].second))continue;
                    assert(q<=Q);
                    for(size_t t=l;t<h;t++){int i=v[t].second;assert(Z(i)*(2*x+i)%q==0);}
                    test(stats,x,D,w,q,int(h-l));
                }
            }
            v.clear();
        }
        active.clear();
    }
}
void out(int H,const Stats& t){
    cout<<"completed_D="<<H<<" contiguous_q="<<min<L>(Q,64LL*H*H/221)
        <<" extension_seeds="<<t.seeds<<" extension_quads="<<t.quads
        <<" windows_with_multiplicity="<<t.windows<<" distinct_extension_q="<<t.mods.size();
    if(t.mods.size()){
        auto b=t.best;
        cout<<" minq="<<*t.mods.begin()<<" maxq="<<*t.mods.rbegin()
            <<" best_hits="<<b.n<<" q="<<b.q<<" a="<<dec(b.a)
            <<" seed_x,D,w="<<b.x<<","<<b.D<<","<<b.w<<" index:root";
        for(int k=0;k<222;k++){L y=square(b.a+Z(k)*b.q);if(y>=0)cout<<" "<<k<<":"<<y;}
    }
    cout<<endl;
}
int main(){
    int goal=iroot(221*Z(Q)/64)+1;init(goal);
    Stats overlap;block(9960001,BASE,overlap);
    cout<<"overlap with previous run: ";out(BASE,overlap);
    assert(overlap.seeds==2 && overlap.quads==2);
    Stats t;auto tic=chrono::steady_clock::now();
    for(int lo=BASE+1;lo<=goal;){
        int hi=min(goal,lo+99999);
        block(lo,hi,t);lo=hi+1;
        bool stop=chrono::duration<double>(chrono::steady_clock::now()-tic).count()>220;
        if((hi-BASE)%1000000==0||hi==goal||stop)out(hi,t);
        if(stop)break;
    }
}
"""
with TemporaryDirectory() as d:
    exe = str(Path(d)/"finish_join")
    subprocess.run(["g++","-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
