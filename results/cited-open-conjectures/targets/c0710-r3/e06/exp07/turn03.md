```python
from pathlib import Path
import tempfile, subprocess

# Choose the minimum-span block among the eight disjoint three-gap blocks.
# If j blocks precede it, x >= jD and the whole square span is at least
# (x+(8-j)D)^2-(x-jD)^2 = 8wq+(56-16j)D^2. Consequently w <= 51.
#
# Generate interior offsets by reduced ratios, then join on (D,w,x).
# Write i/D=n/m in lowest terms, interior index b=gB, w=gW in lowest
# terms, r=Wn-Bm, F=Bm^2-Wn^2. Then 2x/(D/m)=F/r.
# gcd(F,r)=E=gcd(r,WB(W-B)): use F=Wn(m-n)-mr and gcd(n,m)=1.
# Set z=r/E, c=1 if F/E is even and 2 otherwise. The primitive triple
# of roots has initial root cF/(2E) and span cmz. Its scale k satisfies
# k^2 | gcd(b,w)=g since k divides the three roots and gcd(x,q)=1.
# Thus D=kcmz, n=(Bm+Ez)/W, and floor(wi/D)=b forces gEz<m.
# For each divisor E and z this leaves one arithmetic progression for m.
src = r"""
#include <bits/stdc++.h>
using namespace std;
using L=long long; using Z=__int128_t;
constexpr int HMAX=1000000;
constexpr L OLD=116400000;
string dec(Z x){if(x<0)return "-"+dec(-x);string s;do{s+=char(48+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
L sqroot(Z n){
    static const uint64_t mask=[](){uint64_t t=0;for(int i=0;i<64;i++)t|=1ULL<<(i*i%64);return t;}();
    if(n<0||!(mask>>(int(n&63))&1))return -1;
    L r=sqrtl((long double)n);
    while(Z(r)*r>n)--r;while(Z(r+1)*(r+1)<=n)++r;
    return Z(r)*r==n?r:-1;
}
bool possible(L x,int D,int w){
    if(x<0 || 221*(2*x+D)<64LL*w*D)return false;
    int j=min<L>(7,x/D);
    return (8*w-221)*(2*x+D) <= (16*j-56)*L(w)*D;
}
int sp[HMAX+1];
bool enough(L q,int D,int i){
    if(q<=1536)return true;
    int e=__builtin_ctzll(q), bits=e>=3?2:e==2;
    L t=q>>e;
    for(int v:{D,i,D-i})while(v>1){
        int p=sp[v];do v/=p;while(v%p==0);
        if(t%p==0){++bits;do t/=p;while(t%p==0);}
    }
    assert(t==1);
    return bits>=5;
}
struct Record{int n=0; L q=0; Z a=0;};
Record best[3];
set<L> mods,large;
L endpoints=0,quads=0,maxq=0;
void test(int D,int w,L x,L q,int cnt){
    ++endpoints; quads+=L(cnt)*(cnt-1)/2;
    mods.insert(q);maxq=max(maxq,q);if(q>OLD)large.insert(q);
    int band=q<=1536?0:q<=OLD?1:2;
    int low=w-221,P[445]={};L roots[445]; Z xx=Z(x)*x;
    for(int h=low;h<=221;h++){
        int j=h-low;roots[j]=sqroot(xx+Z(h)*q);P[j+1]=P[j]+(roots[j]>=0);
    }
    for(int s=low;s<=0;s++){
        int j=s-low,n=P[j+222]-P[j];
        if(n>best[band].n)best[band]={n,q,xx+Z(s)*q};
        if(n>=25){
            cout<<"WIN N=222 q="<<q<<" a="<<dec(xx+Z(s)*q)<<" index:root";
            for(int t=0;t<222;t++)if(roots[j+t]>=0)cout<<" "<<t<<":"<<roots[j+t];
            cout<<endl;exit(0);
        }
    }
}
struct Cfg{int g,B,W,E,rest,inv,k,c;};
vector<Cfg> cfg[52];
void init(){
    for(int i=2;i<=HMAX;i++)if(!sp[i])for(int j=i;j<=HMAX;j+=i)if(!sp[j])sp[j]=i;
    for(int w=3;w<=51;w++)for(int b=1;b<w;b++){
        int g=gcd(b,w), B=b/g,W=w/g,C=W*B*(W-B),inv=1;
        while((B*inv+1)%W)++inv;
        vector<int> es;
        for(int d=1;d*d<=C;d++)if(C%d==0){
            es.push_back(d);if(d*d!=C)es.push_back(C/d);
        }
        for(int E:es)for(int k=1;k*k<=g;k++)if(g%(k*k)==0)
            for(int c:{1,2})cfg[w].push_back({g,B,W,E,C/E,inv,k,c});
    }
}
using Pair=pair<L,int>;
void block(int lo,int hi){
    vector<vector<Pair>> rows(hi-lo+1);
    for(int w=3;w<=51;w++){
        for(auto f:cfg[w]){
            auto [g,B,W,E,rest,inv,k,c]=f;int kc=k*c;
            for(int z=1;L(kc)*g*E*z*z<hi;z++){
                if(gcd(z,rest)!=1)continue;
                int st=kc*z,r=E*z;
                int m0=max(g*r+1,(lo+st-1)/st),m1=hi/st;
                if(m0>m1)continue;
                int m=m0+(inv*(r%W)%W-m0%W+W)%W;
                for(int n=(B*m+r)/W;m<=m1;m+=W,n+=B){
                    L F=L(B)*m*m-L(W)*n*n;
                    if(F<0)continue;
                    L f0=F/E;
                    if((f0&1)!=(c==2))continue;
                    int D=st*m;
                    L x=L(k)*(c==2?f0:f0/2);
                    if(!possible(x,D,w))continue;
                    rows[D-lo].emplace_back(x,st*n);
                }
            }
        }
        for(int D=lo;D<=hi;D++){
            auto &v=rows[D-lo];sort(v.begin(),v.end());
            v.erase(unique(v.begin(),v.end()),v.end());
            if(hi<=160){
                vector<Pair> valid,direct;
                for(auto [x,i]:v){
                    L num=L(D)*(2*x+D);
                    if(num%w==0 && gcd(x,num/w)==1)valid.emplace_back(x,i);
                }
                for(int i=1;i<D;i++){
                    int r=w*i%D;
                    if(!r||w*i/D<1)continue;
                    L num=L(D)*i*(D-i);
                    if(num%r)continue;
                    L q=num/r,t=L(w)*q;
                    if(t%D || (t/D-D)%2)continue;
                    L x=(t/D-D)/2;
                    if(possible(x,D,w)&&gcd(x,q)==1)direct.emplace_back(x,i);
                }
                sort(direct.begin(),direct.end());assert(valid==direct);
            }
            for(size_t l=0,h;l<v.size();l=h){
                L x=v[l].first;
                for(h=l+1;h<v.size()&&v[h].first==x;h++);
                if(h-l<2)continue;
                Z num=Z(D)*(2*x+D);
                if(num%w)continue;
                L q=num/w;
                if(gcd(q,x)!=1 || !enough(q,D,v[l].second))continue;
                for(size_t t=l;t<h;t++){int i=v[t].second;assert(Z(i)*(2*x+i)%q==0);}
                test(D,w,x,q,h-l);
            }
            v.clear();
        }
    }
}
void report(int H){
    cout<<"H="<<H<<" contiguous_q="<<64LL*H*H/221<<" endpoints="<<endpoints
        <<" quads="<<quads<<" distinct_q="<<mods.size()<<" maxq="<<maxq
        <<" distinct_q_above_116400000="<<large.size();
    for(auto z:best)cout<<" [hits,q,a "<<z.n<<","<<z.q<<","<<dec(z.a)<<"]";
    cout<<endl;
}
int main(){
    init();auto start=chrono::steady_clock::now();
    block(3,160);report(160);
    for(int lo=161;lo<=HMAX;){
        int hi=min(HMAX,((lo-1)/10000+1)*10000);
        block(lo,hi);report(hi);lo=hi+1;
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>215)break;
    }
}
"""
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"join")
    subprocess.run(["g++","-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
