```python
from pathlib import Path
import hashlib
import shutil
import subprocess
import tempfile

work = Path("sq70-gg9_uof0")
if not (work / "rank.tsv").is_file():
    work = Path(tempfile.mkdtemp(prefix="sq70-disk-", dir="."))
work = work.resolve()
print("experiment directory:", work, flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using Z=int64_t; using U=uint64_t;
using S=array<int,6>; using E=array<Z,5>;
const vector<int> small={2,3,5,7,11,13,17,19,23,29,31};
const vector<int> pp={7,11,13,17,19,23,29,31,37,41,43,47,53,59,61};
int qr[62][62],vv[35][11],C[36][8];
U allowed[62][2][62];
int mod(Z a,int m){int r=a%m;return r<0?r+m:r;}
int inv(int a,int m){
    int b=m,x=1,y=0;
    while(b){int q=a/b,t=a%b;a=b;b=t;t=x-q*y;x=y;y=t;}
    assert(a==1);return mod(x,m);
}
U nextmask(U x){U t=x&-x,b=x+t;return b+((x^b)/t>>2);}
int vp(Z x,int p){assert(x);int n=0;while(x%p==0){++n;x/=p;}return n;}
struct Model{int c;Z a,b;E e;};
Model model(S s){
    Model M{};tuple<Z,Z,int> best{INT64_MAX,0,0};
    for(int c:s){
        Z a=1,b=1;int neg=0;
        for(int i:s)neg+=i<c;
        for(int j=0;j<11;++j){
            int sm=0,m=0;
            for(int i:s)if(i!=c){int v=vv[abs(i-c)][j];m=max(m,v);sm+=v;}
            int k=m+((sm-m)&1);
            for(int t=0;t<k;++t)a*=small[j];
            for(int t=0;t<(5*k-sm)/2;++t)b*=small[j];
        }
        if(neg&1)a=-a;
        E e;int k=0;Z mx=0;
        for(int i:s)if(i!=c){e[k++]=-a/(i-c);mx=max(mx,Z(abs(e[k-1])));}
        sort(e.begin(),e.end());auto key=make_tuple(mx,b,c);
        if(key<best){best=key;M={c,a,b,e};}
    }
    return M;
}
struct Basis{
    U row[64]={};int n=0;
    void put(U x){while(x){int i=63-__builtin_clzll(x);
        if(!row[i]){row[i]=x;++n;return;}x^=row[i];}}
    U rem(U x){for(int i=14;i>=0;--i)if(x>>i&1)x^=row[i];return x;}
};
int cl(Z z,int p){
    assert(z);
    if(p==2){int k=__builtin_ctzll(U(z)),u=(z/(Z(1)<<k))&7;
        return 4*(k&1)+2*(u==3||u==5)+(u%4==3);}
    int k=0;while(z%p==0){z/=p;k^=1;}
    return 2*k+int(!qr[p][mod(z,p)]);
}
// Fallback only if the previous run's table is not persistent.
array<int,3> bound(Model M){
    E e=M.e;vector<int> bad;
    for(int p:small){bool use=p==2;
        for(int i=0;i<5;++i)for(int j=0;j<i;++j)use|=(e[i]-e[j])%p==0;
        if(use)bad.push_back(p);}
    int dim=2+4*bad.size();Basis eq;
    for(int p:bad){
        int w=p==2?3:2,goal=p==2?6:4;Basis L;
        for(int i=0;i<5;++i){
            U t=0;int d=0;
            for(int j=0;j<5;++j)if(i!=j){int k=cl(e[i]-e[j],p);d^=k;t|=U(k)<<(w*j);}
            L.put(t|(U(d)<<(w*i)));
        }
        U D=0;for(int j=0;j<5;++j)D|=U(cl(-e[j],p))<<(w*j);L.put(D);
        auto tryx=[&](Z x,Z den){int k=cl(den,p),v=0;U t=0;
            for(int i=0;i<5;++i){Z z=x-den*e[i];if(!z)return;
                int a=cl(z,p)^k;v^=a;t|=U(a)<<(w*i);}
            if(!v)L.put(t);};
        if(p==2)for(int d:{2,4})for(int x:{1,3,5,7})tryx(x,d);
        for(int i=0;i<5&&L.n<goal;++i){
            int dep=0;for(int j=0;j<5;++j)if(i!=j)dep=max(dep,vp(e[i]-e[j],p));
            Z pk=1;for(int k=0;k<dep+4&&L.n<goal;++k,pk*=p){
                if(p==2)for(int u:{1,3,5,7})tryx(e[i]+pk*u,1);
                else for(int u=1;u<p;++u)tryx(e[i]+pk*u,1);}
        }
        int st=p==2?1:0,step=p==2?2:1,lim=p==2?8:p;
        for(int b=st;b<lim&&L.n<goal;b+=step)for(int d=st;d<lim&&L.n<goal;d+=step){
            int ds=mod(b*b-4*d,p);if(p!=2&&(!ds||qr[p][ds]))continue;
            U t=0;int par=0;
            for(int i=0;i<5;++i){int u=cl(e[i]*e[i]+b*e[i]+d,p);
                par^=u;t|=U(u)<<(w*i);}
            if(par)continue;
            if(p==2){int a0=1,a1=0;
                for(Z r:e){int v=(-r*a0-d*a1)&7;a1=(a0-(r+b)*a1)&7;a0=v;}
                bool ok=false;for(int i=0;i<8;++i)for(int j=0;j<8;++j)
                    ok|=((i*i-d*j*j)&7)==a0&&((2*i*j-b*j*j)&7)==a1;
                if(!ok)continue;}
            L.put(t);
        }
        assert(L.n==goal);
        vector<U> col;
        for(int st:{1,3}){U t=0;for(int j=st;j<5;++j)t|=U(cl(-1,p))<<(w*j);
            col.push_back(L.rem(t));}
        for(int ell:bad){U t=cl(ell,p);for(int j=1;j<5;++j)col.push_back(L.rem(t|(t<<(j*w))));}
        for(int j=0;j<5*w;++j){U t=0;for(int i=0;i<dim;++i)t|=((col[i]>>j)&1)<<i;eq.put(t);}
    }
    return {dim-eq.n-4,dim,eq.n};
}
void restore(){
    ofstream out("rank.tsv");assert(out);
    for(U t=31;t<(U(1)<<34);t=nextmask(t)){
        S s{},v;int j=1,g=0;for(U x=t;x;x&=x-1){int i=1+__builtin_ctzll(x);s[j++]=i;g=gcd(g,i);}
        if(g!=1)continue;for(int i=0;i<6;++i)v[i]=s[5]-s[5-i];if(v<s)continue;
        Model M=model(s);auto r=bound(M);assert(r[0]>=0);
        out<<((t<<1)|1)<<'\t'<<r[0]<<'\t'<<r[1]<<'\t'<<r[2]<<'\t'<<M.c<<'\t'<<M.a<<'\t'<<M.b;
        for(Z e:M.e)out<<'\t'<<e;out<<'\n';
    }
}
int jacorder(const E& e,int p){
    int r[5],nr=2,c1=p+1,c2=p*p+1;
    while(qr[p][nr])++nr;
    for(int j=0;j<5;++j)r[j]=mod(e[j],p);
    int chi[62];chi[0]=0;for(int i=1;i<p;++i)chi[i]=qr[p][i]?1:-1;
    for(int x=0;x<p;++x){
        int f=1,sq[5];for(int j=0;j<5;++j){
            int v=mod(x-r[j],p);f=f*v%p;sq[j]=v*v%p;}
        c1+=chi[f];
        for(int y=0;y<=(p-1)/2;++y){
            int t=nr*y*y%p,g=1;
            for(int j=0;j<5;++j)g=g*(sq[j]+p-t)%p;
            c2+=(y?2:1)*chi[g];
        }
    }
    int N=(c1*c1+c2)/2-p;
    assert((c1*c1+c2)%2==0&&N%16==0);return N;
}
bool good(Model M,int p){
    if(M.a%p==0||M.b%p==0)return false;
    for(int i=0;i<5;++i)for(int j=0;j<i;++j)if((M.e[i]-M.e[j])%p==0)return false;
    return true;
}
bool nochoice(S s,int p){
    U a=~U(0),b=a;for(int i:s){a&=allowed[p][0][i%p];b&=allowed[p][1][i%p];}
    return !(a|b);
}
struct Witness{int n=0,l0=0,l1=0,g0=0,g2=0;};
// At P=(0,B), D=[P-O]. If nD reduces to zero, lift the unique
// pole-order-n monic function vanishing to order at least n-2 at P.
// Its two residual zeros reduce to 2P. Their Mumford u polynomial
// determines log(nD)/p in the chart at 2P, including small-order cases.
Witness disk(Model M,int p){
    int N=jacorder(M.e,p),ex=N/8,m=p*p;
    // J[2](Fp) has order 16; quotienting by the cyclic group <D>
    // leaves at least 8 elements of order dividing 2.
    vector<int> f(6);f[0]=1;int deg=0;
    for(Z e:M.e){int r=mod(-e,m);for(int i=deg+1;i>=0;--i)
        f[i]=((i?f[i-1]:0)+r*f[i])%m;++deg;}
    vector<int> y(ex+2);y[0]=mod(M.b,m);int ii=inv(2*y[0]%m,m);
    for(int k=1;k<=ex+1;++k){Z z=k<6?f[k]:0;
        for(int i=1;i<k;++i)z-=Z(y[i])*y[k-i];
        y[k]=mod(z,m)*ii%m;}
    for(int n=5;n<=ex;++n)if(ex%n==0){
        int d=n/2,h=d-2,odd=n&1,start=d+odd;
        // f_n=a(X)+b(X)Y. In even degree a_d=1; in odd degree b_h=1.
        vector<int> mat(h*(h+1)),b(h+odd);
        auto at=[&](int i,int j)->int&{return mat[i*(h+1)+j];};
        for(int i=0;i<h;++i){int k=start+i;
            for(int j=0;j<h;++j)at(i,j)=y[k-j];
            at(i,h)=mod(odd?-y[k-h]:-int(k==d),m);}
        bool invertible=true;
        for(int k=0;k<h;++k){
            int i=k;while(i<h&&at(i,k)%p==0)++i;
            if(i==h){invertible=false;break;}
            if(i!=k)for(int j=k;j<=h;++j)swap(at(k,j),at(i,j));
            int iv=inv(at(k,k),m);
            for(int j=k;j<=h;++j)at(k,j)=at(k,j)*iv%m;
            for(i=k+1;i<h;++i){int v=at(i,k);
                if(v)for(int j=k+1;j<=h;++j)at(i,j)=(at(i,j)+(m-v)*at(k,j))%m;}
        }
        if(!invertible)continue;
        for(int i=h-1;i>=0;--i){Z z=at(i,h);
            for(int j=i+1;j<h;++j)z-=Z(at(i,j))*b[j];b[i]=mod(z,m);}
        if(odd)b[h]=1;
        auto coef=[&](int k){Z z=(!odd&&k==d);for(int j=0;j<int(b.size());++j)z+=Z(b[j])*y[k-j];return mod(z,m);};
        int g0=coef(n-2),g1=coef(n-1),g2=coef(n),g3=coef(n+1);
        if(g0%p||g1%p)continue;
        assert(g2%p);
        int gi=inv(g2%p,p);
        int u0=g0/p*gi%p,u1=mod(g1/p-u0*(g3%p),p)*gi%p;
        int l1=u0*(ii%p)%p;
        int l0=mod(u1-u0*(y[1]%p)*inv(y[0]%p,p),p)*(ii%p)%p;
        return {n,l0,l1,g0,g2};
    }
    assert(false && "the known exponent must annihilate D");return {};
}
int ix(S s){int v=0;for(int j=0;j<6;++j)v+=C[s[j]][j+1];return v;}
int main(){
    for(int p=2;p<=61;++p)for(int i=1;i<p;++i)qr[p][i*i%p]=1;
    for(int n=1;n<35;++n)for(int j=0;j<11;++j)vv[n][j]=vp(n,small[j]);
    C[0][0]=1;for(int n=1;n<=35;++n){C[n][0]=1;
        for(int j=1;j<=7;++j)C[n][j]=C[n-1][j]+C[n-1][j-1];}
    for(int p:pp)for(int i=0;i<p;++i)for(int t=0;t<p;++t){
        int v=(i+t)%p;if(!v||qr[p][v])allowed[p][0][i]|=U(1)<<t;
        if(!v||!qr[p][v])allowed[p][1][i]|=U(1)<<t;}
    Model cal=model({0,1,2,8,17,23});
    for(auto [p,delta,z0,z1]:vector<array<int,4>>{{19,48,6,3},{47,280,30,30},{59,206,0,13}}){
        auto w=disk(cal,p);
        cout<<"independent jet calibration p,n,log/p,g0,g2: "<<p<<" "<<w.n<<" "<<w.l0<<" "<<w.l1<<" "<<w.g0<<" "<<w.g2<<endl;
        assert(delta%w.n==0&&mod(w.l0*(delta/w.n)-z0,p)==0&&mod(w.l1*(delta/w.n)-z1,p)==0);
    }
    if(!ifstream("rank.tsv")){cout<<"restoring previous exact rank table"<<endl;restore();}
    ifstream in("rank.tsv");ofstream out("disk.tsv");
    vector<uint8_t> six(C[35][6],0);
    map<int,int> ph,remaining;int rows=0,eligible=0,wins=0;
    int r,dim,eq;U mask;Model M;
    while(in>>mask>>r>>dim>>eq>>M.c>>M.a>>M.b){
        for(Z& e:M.e)in>>e;assert(in);++rows;
        if(r>1)continue;++eligible;S s;int k=0;
        for(U x=mask;x;x&=x-1)s[k++]=__builtin_ctzll(x);assert(k==6);
        for(int p:pp)if(nochoice(s,p)&&good(M,p)){
            auto w=r?disk(M,p):Witness{};
            if(r&&!w.l1)continue;
            ++wins;++ph[p];out<<mask<<'\t'<<p<<'\t'<<w.n<<'\t'<<w.l0<<'\t'<<w.l1
                               <<'\t'<<w.g0<<'\t'<<w.g2<<'\n';
            S v;for(int j=0;j<6;++j)v[j]=s[5]-s[5-j];
            for(auto a:{s,v})for(int h=1;h*s[5]<=34;++h)for(int b=0;b+h*s[5]<=34;++b){
                S t;for(int j=0;j<6;++j)t[j]=b+h*a[j];six[ix(t)]=1;}
            break;
        }
    }
    assert(rows==136395&&eligible==44514);
    cout<<"canonical rank<=1 sextets "<<eligible<<", outright forbidden "<<wins
        <<", not certified forbidden "<<eligible-wins<<"\nfirst successful witness prime:";
    for(auto [p,n]:ph)cout<<" "<<p<<":"<<n;
    cout<<"\nforbidden sextet placements in [0,34]: "<<count(six.begin(),six.end(),1)<<endl;
    int hist[8]={};
    for(U t=63;t<(U(1)<<34);t=nextmask(t)){
        array<int,7> s{};int j=1;for(U x=t;x;x&=x-1)s[j++]=1+__builtin_ctzll(x);
        int n=0;for(int k=0;k<7;++k){S a;int l=0;
            for(int i=0;i<7;++i)if(i!=k)a[l++]=s[i];n+=six[ix(a)];}
        ++hist[n];
    }
    assert(accumulate(hist,hist+8,0)==1344904);
    cout<<"number of forbidden sextets per normalized seven:";
    for(int i=0;i<8;++i)cout<<" "<<i<<":"<<hist[i];
    cout<<"\nsevens excluded before slope-list and multi-prime extension tests: "<<1344904-hist[0]<<endl;
}
'''
cc = next((shutil.which(x) for x in ("c++", "g++", "clang++") if shutil.which(x)), None)
if cc is None:
    print("No compiler; global disk computation not run.")
else:
    build = subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", "disk"],
                           cwd=work, input=src, text=True, capture_output=True)
    if build.returncode:
        print(build.stderr[:4000])
    else:
        subprocess.run(["./disk"], cwd=work, check=True, timeout=278)
        print("disk.tsv sha256:", hashlib.sha256((work / "disk.tsv").read_bytes()).hexdigest())
```
