```python
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
from subprocess import run

# Search complete 14-masks. Short forbidden sextets are reused across all
# seeds; if a full mask passes them, try to certify a longer sextet from
# that very mask. Cache failures too, but never prune on a failed test.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using I=int64_t; using U=uint64_t; using W=__uint128_t;
using S=array<int,6>; using E=array<I,5>;
vector<int> ps;
int qr[80][80],val[70][20],C[70][6],L[15];
U trans[64][2][64];
W bit(int i){return W(1)<<i;}
W below(int n){return bit(n)-1;}
int first(W v){return U(v)?__builtin_ctzll(U(v)):64+__builtin_ctzll(U(v>>64));}
int pop(W v){return __builtin_popcountll(U(v))+__builtin_popcountll(U(v>>64));}
int md(I v,int p){int z=v%p;return z<0?z+p:z;}
int inv(int a,int m){int b=m,x=1,y=0;
    while(b){int q=a/b,t=a%b;a=b;b=t;t=x-q*y;x=y;y=t;}
    assert(a==1);return md(x,m);}
int vp(I z,int p){assert(z);int k=0;while(z%p==0){++k;z/=p;}return k;}
int cl(I z,int p){assert(z);
    if(p==2){int k=__builtin_ctzll(U(z)),u=(z/(I(1)<<k))&7;
        return 4*(k&1)+2*(u==3||u==5)+(u%4==3);}
    int k=0;while(z%p==0){z/=p;k^=1;}
    return 2*k+!qr[p][md(z,p)];}
struct Basis{U a[64]={};int n=0;
    void put(U x){while(x){int i=63-__builtin_clzll(x);
        if(!a[i]){a[i]=x;++n;return;}x^=a[i];}}
    U rem(U x){for(int i=14;i>=0;--i)if(x>>i&1)x^=a[i];return x;}
};
struct Mdl{I A,B;E e;};
Mdl model(S s){
    Mdl best{}; I bestmax=INT64_MAX;
    for(int c:s){
        I a=1,b=1;int neg=0;
        for(int i:s)neg+=i<c;
        for(int j=0;j<int(ps.size())&&ps[j]<=s[5];++j){
            int sm=0,m=0;
            for(int i:s)if(i!=c){int v=val[abs(i-c)][j];m=max(m,v);sm+=v;}
            int k=m+((sm-m)&1);
            for(int t=0;t<k;++t)a*=ps[j];
            for(int t=0;t<(5*k-sm)/2;++t)b*=ps[j];
        }
        if(neg&1)a=-a;
        E e;int j=0;I mx=0;
        for(int i:s)if(i!=c){assert(a%(i-c)==0);e[j++]=-a/(i-c);mx=max(mx,I(abs(e[j-1])));}
        if(mx<bestmax||(mx==bestmax&&b<best.B)){sort(e.begin(),e.end());bestmax=mx;best={a,b,e};}
    }
    return best;
}
int bound(const Mdl& m,int span){
    auto e=m.e;vector<int> bad;
    for(int p:ps){if(p>span)break;
        bool use=p==2;
        for(int i=1;i<5;++i)for(int j=0;j<i;++j)use|=(e[i]-e[j])%p==0;
        if(use)bad.push_back(p);}
    int dim=2+4*bad.size();if(dim>=64)return 99;
    Basis eq;
    for(int p:bad){
        int w=p==2?3:2,goal=p==2?6:4;Basis loc;
        for(int i=0;i<5;++i){U v=0;int d=0;
            for(int j=0;j<5;++j)if(i!=j){int k=cl(e[i]-e[j],p);v|=U(k)<<(w*j);d^=k;}
            loc.put(v|(U(d)<<(w*i)));}
        U dv=0;for(int j=0;j<5;++j)dv|=U(cl(-e[j],p))<<(w*j);loc.put(dv);
        auto tryx=[&](I n,I den){
            int d=cl(den,p),v=0;U t=0;
            for(int j=0;j<5;++j){I a=n-den*e[j];if(!a)return;
                int k=cl(a,p)^d;v^=k;t|=U(k)<<(w*j);}
            if(!v)loc.put(t);};
        if(p==2&&loc.n<goal)for(int den:{2,4})for(int a:{1,3,5,7})tryx(a,den);
        for(int i=0;i<5&&loc.n<goal;++i){
            int dep=0;for(int j=0;j<5;++j)if(j!=i)dep=max(dep,vp(e[i]-e[j],p));
            I pk=1;
            for(int k=0;k<dep+4&&loc.n<goal;++k,pk*=p){
                if(p==2)for(int a:{1,3,5,7})tryx(e[i]+pk*a,1);
                else for(int a=1;a<p;++a)tryx(e[i]+pk*a,1);}
        }
        int st=p==2?1:0,lim=p==2?8:p,step=p==2?2:1;
        for(int b=st;b<lim&&loc.n<goal;b+=step)for(int d=st;d<lim&&loc.n<goal;d+=step){
            int ds=md(b*b-4*d,p);if(p!=2&&(!ds||qr[p][ds]))continue;
            U t=0;int v=0;for(int j=0;j<5;++j){int k=cl(e[j]*e[j]+b*e[j]+d,p);v^=k;t|=U(k)<<(w*j);}
            if(v)continue;
            if(p==2){int a0=1,a1=0;
                for(I r:e){int v=(-r*a0-d*a1)&7;a1=(a0-(r+b)*a1)&7;a0=v;}
                bool ok=false;for(int i=0;i<8;++i)for(int j=0;j<8;++j)
                    ok|=((i*i-d*j*j)&7)==a0&&((2*i*j-b*j*j)&7)==a1;
                if(!ok)continue;}
            loc.put(t);
        }
        assert(loc.n<=goal);if(loc.n!=goal)continue;
        U col[64];int n=0;
        for(int k:{1,3}){U t=0;for(int j=k;j<5;++j)t|=U(cl(-1,p))<<(j*w);
            col[n++]=loc.rem(t);}
        for(int ell:bad){U t=cl(ell,p);for(int j=1;j<5;++j)col[n++]=loc.rem(t|(t<<(j*w)));}
        assert(n==dim);
        for(int j=0;j<5*w;++j){U x=0;for(int i=0;i<n;++i)x|=((col[i]>>j)&1)<<i;eq.put(x);}
    }
    int r=dim-eq.n-4;assert(r>=0);return r;
}
bool good(const Mdl& m,int p){if(!md(m.A,p)||!md(m.B,p))return false;
    for(int i=0;i<5;++i)for(int j=0;j<i;++j)if((m.e[i]-m.e[j])%p==0)return false;return true;}
bool empty_trans(S s,int p){U a=~U(0),b=a;
    for(int i:s){a&=trans[p][0][i%p];b&=trans[p][1][i%p];}return !(a|b);}
array<int,3> jet(const Mdl& m,int p){
    int r[5],nr=2,c1=p+1,c2=p*p+1;while(qr[p][nr])++nr;
    int chi[64];chi[0]=0;for(int i=1;i<p;++i)chi[i]=qr[p][i]?1:-1;
    for(int i=0;i<5;++i)r[i]=md(m.e[i],p);
    for(int x=0;x<p;++x){int f=1,sq[5];
        for(int j=0;j<5;++j){int z=md(x-r[j],p);f=f*z%p;sq[j]=z*z%p;}
        c1+=chi[f];
        for(int y=0;y<=(p-1)/2;++y){int t=nr*y*y%p,g=1;
            for(int j=0;j<5;++j)g=g*(sq[j]+p-t)%p;c2+=(y?2:1)*chi[g];}}
    int N=(c1*c1+c2)/2-p;assert(N%16==0);
    int ex=N/8,M=p*p,f[6]={1},d=0;
    for(I e:m.e){int t=md(-e,M);for(int j=d+1;j>=0;--j)f[j]=((j?f[j-1]:0)+t*f[j])%M;++d;}
    vector<int> y(ex+2);y[0]=md(m.B,M);int ii=inv(2*y[0]%M,M),have=0;
    for(int n=5;n<=ex;++n)if(ex%n==0){
        while(have<n+1){int k=++have;I z=k<6?f[k]:0;
            for(int j=1;j<k;++j)z-=I(y[j])*y[k-j];y[k]=md(z,M)*ii%M;}
        int d=n/2,h=d-2,odd=n&1;vector<int> row(h*(h+1)),b(h+odd);
        auto at=[&](int i,int j)->int&{return row[i*(h+1)+j];};
        for(int i=0;i<h;++i){int k=d+odd+i;
            for(int j=0;j<h;++j)at(i,j)=y[k-j];at(i,h)=md(odd?-y[k-h]:-int(i==0),M);}
        bool ok=true;
        for(int k=0;k<h;++k){int a=k;while(a<h&&at(a,k)%p==0)++a;
            if(a==h){ok=false;break;}if(a!=k)for(int j=k;j<=h;++j)swap(at(a,j),at(k,j));
            int iv=inv(at(k,k),M);for(int j=k;j<=h;++j)at(k,j)=at(k,j)*iv%M;
            for(int i=k+1;i<h;++i){int v=at(i,k);if(v)for(int j=k+1;j<=h;++j)at(i,j)=(at(i,j)+(M-v)*at(k,j))%M;}}
        if(!ok)continue;
        for(int i=h-1;i>=0;--i){I z=at(i,h);for(int j=i+1;j<h;++j)z-=I(at(i,j))*b[j];b[i]=md(z,M);}
        if(odd)b[h]=1;
        auto cf=[&](int k){I z=!odd&&k==d;for(int j=0;j<int(b.size());++j)z+=I(b[j])*y[k-j];return md(z,M);};
        int g0=cf(n-2),g1=cf(n-1);if(g0%p||g1%p)continue;
        int g2=cf(n),g3=cf(n+1);assert(g2%p);
        int gi=inv(g2%p,p),u0=g0/p*gi%p,u1=md(g1/p-u0*(g3%p),p)*gi%p;
        return {n,md(u1-u0*(y[1]%p)*inv(y[0]%p,p),p)*(ii%p)%p,u0*(ii%p)%p};
    }
    return {0,0,0};
}
S canonical(S s){int g=0,b=s[0];for(int& x:s){x-=b;g=gcd(g,x);}
    for(int& x:s)x/=g;S v;for(int j=0;j<6;++j)v[j]=s[5]-s[5-j];return min(s,v);}
U key(S s){U x=0;for(int i:s)x=(x<<7)|i;return x;}
unordered_map<U,int> cache;
int proof(S s){
    auto it=cache.find(key(s));if(it!=cache.end())return it->second;
    int pwin=0;auto m=model(s);int r=bound(m,s[5]);
    if(r<=1)for(int p:ps){if(p>61)break;if(p<7||!empty_trans(s,p)||!good(m,p))continue;
        if(!r||jet(m,p)[2]){pwin=p;break;}}
    cache.emplace(key(s),pwin);return pwin;
}
vector<W> ban[7];
int rowid(const int* a,int k){int v=0;for(int j=1;j<k-1;++j)v+=C[a[j]-a[0]-1][j];return v;}
void place(const int* a,int k){int d=a[k-1],s[6];
    for(int rev=0;rev<2;++rev)for(int h=1;h*d<70;++h){
        for(int j=0;j<k;++j)s[j]=h*(rev?d-a[k-1-j]:a[j]);
        ban[k][rowid(s,k)]|=bit(h*d);}}
W lookup5(int a,int b,int c,int d,int e){
    int id=C[b-a-1][1]+C[c-a-1][2]+C[d-a-1][3]+C[e-a-1][4];
    return ban[6][id]<<a;}
int hits[14]; I nodes[15]={},leaves=0,stale=0,learned=0,unknown=0;
bool stopped=false,timeout_=false;
auto clk=chrono::steady_clock::now();
int sec(){return chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-clk).count();}
void newleaf(){
    ++leaves;vector<S> ss;ss.reserve(3003);
    for(int a=0;a<9;++a)for(int b=a+1;b<10;++b)for(int c=b+1;c<11;++c)
    for(int d=c+1;d<12;++d)for(int e=d+1;e<13;++e)for(int f=e+1;f<14;++f){
        S s=canonical({hits[a],hits[b],hits[c],hits[d],hits[e],hits[f]});
        auto it=cache.find(key(s));if(it!=cache.end()){if(it->second){++stale;return;}}
        else ss.push_back(s);}
    sort(ss.begin(),ss.end(),[](S a,S b){return a[5]!=b[5]?a[5]<b[5]:a<b;});
    for(auto s:ss)if(proof(s)){place(s.data(),6);++learned;return;}
    ++unknown;if(unknown<=3){cout<<"UNRESOLVED full mask:";for(int x:hits)cout<<" "<<x;cout<<endl;}
    if(unknown==10)stopped=true;
}
void dfs(int n,W pool){
    ++nodes[n];if(n==14){newleaf();return;}
    if(n==7 && !(nodes[n]%1000) && sec()>250){timeout_=stopped=true;return;}
    int z=hits[n-1],low=z+1;
    for(int k=2;k<=min(12,n+1);++k)low=max(low,hits[n+1-k]+L[k]);
    pool &= ~below(low);
    if(pop(pool)<14-n)return;
    W killed=0;
    for(int a=0;a<n-2;++a)for(int b=a+1;b<n-1;++b){
        int A=hits[a],B=hits[b];killed|=ban[4][C[B-A-1][1]+C[z-A-1][2]]<<A;
        for(int c=b+1;c<n-1;++c){int H=hits[c];
            killed|=ban[5][C[B-A-1][1]+C[H-A-1][2]+C[z-A-1][3]]<<A;
            for(int e=c+1;e<n-1;++e)killed|=lookup5(A,B,H,hits[e],z);
        }}
    pool&=~killed;
    if(pop(pool)<14-n)return;
    int cap=69-L[14-n];if(n==6)cap=min(cap,34);
    W opts=pool&below(cap+1);
    while(opts&&!stopped){
        int i=first(opts);opts&=opts-1;pool&=~bit(i);
        if(pop(pool)<13-n)break;
        hits[n]=i;dfs(n+1,pool);
    }
}
int main(){
    for(int p=2;p<70;++p){bool prime=true;for(int j=2;j*j<=p;++j)if(p%j==0)prime=false;
        if(prime){ps.push_back(p);for(int j=1;j<p;++j)qr[p][j*j%p]=1;}}
    for(int n=1;n<70;++n)for(int j=0;j<int(ps.size());++j)val[n][j]=vp(n,ps[j]);
    C[0][0]=1;for(int n=1;n<70;++n){C[n][0]=1;for(int j=1;j<=5;++j)C[n][j]=C[n-1][j-1]+C[n-1][j];}
    for(int p:ps)if(p>=7&&p<=61)for(int i=0;i<p;++i)for(int t=0;t<p;++t){
        int a=(t+i)%p;if(!a||qr[p][a])trans[p][0][i]|=U(1)<<t;
        if(!a||!qr[p][a])trans[p][1][i]|=U(1)<<t;}
    for(int k=4;k<=6;++k)ban[k].resize(C[69][k-2]);
    for(array<int,4> s:vector<array<int,4>>{{0,1,2,3},{0,1,3,4},{0,1,4,5},{0,2,3,5},{0,1,5,6}})place(s.data(),4);
    for(array<int,5> s:vector<array<int,5>>{{0,1,2,4,7},{0,1,4,7,8},{0,1,2,9,11}})place(s.data(),5);
    // For |q|>168 a hit-anchored affine subprogression cannot attain any
    // of these complete rows. Its square-normalized step is >= |q|,
    // since gcd(a+tq,hq) divides h when gcd(a,q)=1.
    for(int b=1;b<7;++b)for(int c=b+1;c<8;++c)for(int d=c+1;d<9;++d)for(int e=d+1;e<=9;++e){
        int a[]={0,b,c,d,e};place(a,5);}
    for(int b=1;b<=10;++b)for(int c=b+1;c<=11;++c)for(int d=c+1;d<=12;++d)
    for(int e=d+1;e<=13;++e)for(int f=e+1;f<=14;++f){int a[]={0,b,c,d,e,f};place(a,6);}
    int lens[]={0,0,1,2,4,10,15,22,26,35,40,51,52,0,0};
    for(int k=1;k<=14;++k){L[k]=max(k-1,lens[k]);for(int j=2;j<k;++j)L[k]=max(L[k],L[j]+L[k-j+1]);}
    cout<<"minimum spans used for k=1,...,14:";for(int k=1;k<=14;++k)cout<<" "<<L[k];cout<<endl;
    int pairs=0,maxsmall=0;
    for(int q=1;q<=168;++q)for(int w=0;26*w+169<=69*q;++w)if(gcd(w,q)==1){
        ++pairs;int k=0;for(int i=0;i<70;++i){int a=w*w+q*i,r=int(sqrt(double(a)));
            assert(r*r<=a&&(r+1)*(r+1)>a);k+=r*r==a;}maxsmall=max(maxsmall,k);}
    cout<<"small-step eligible primitive pairs, maximum hits: "<<pairs<<" "<<maxsmall<<endl;
    assert(maxsmall==13);
    int shortproof=0;
    for(int f=5;f<=34;++f)for(int e=4;e<f;++e)for(int d=3;d<e;++d)
    for(int c=2;c<d;++c)for(int b=1;b<c;++b){S s={0,b,c,d,e,f};
        if(canonical(s)!=s)continue;
        if(proof(s)){++shortproof;place(s.data(),6);}}
    cout<<"rebuilt canonical short sextets, outright obstructions, seconds: "<<cache.size()<<" "<<shortproof<<" "<<sec()<<endl;
    assert(cache.size()==136395&&shortproof==44207);
    // Normalize the first of 14 hits to 0. If the first 35 terms have
    // fewer than 7, reflect the entire hit set about its last hit: the
    // other half then gives at least 7 in its first 35. All filters are
    // sign-independent. This covers internal and leftward extensions too.
    hits[0]=0;dfs(1,below(70)^1);
    cout<<"tree exhausted "<<!stopped<<"; time cutoff "<<timeout_<<"; nodes by hit count:";
    for(int k=1;k<=14;++k)cout<<" "<<k<<":"<<nodes[k];
    cout<<"\nfull leaves "<<leaves<<", stale cached exclusions "<<stale<<", new long sextet exclusions "
        <<learned<<", unresolved "<<unknown<<", total sextet classes queried "<<cache.size()<<", seconds "<<sec()<<endl;
}
'''
cc = which("c++") or which("g++") or which("clang++")
if cc:
    with TemporaryDirectory(prefix="sq70-tree-", dir=".") as tmp:
        exe = Path(tmp).resolve() / "tree"
        build = run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                    input=src, text=True, capture_output=True)
        if build.returncode:
            print(build.stderr[:4000])
        else:
            run([str(exe)], check=True, timeout=278)
else:
    print("No C++ compiler; extension tree not tested.")
```
