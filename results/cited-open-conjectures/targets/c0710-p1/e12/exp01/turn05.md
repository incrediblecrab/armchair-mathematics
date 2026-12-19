```python
from pathlib import Path
import shutil
import subprocess
import tempfile

# Scale the split descent from the 620 sampled sextets to every sextet in
# 35 terms. Keep the rank table separate from disk certificates: a rank
# bound, even zero, is not counted here as a forbidden pattern.
work = Path(tempfile.mkdtemp(prefix="sq70-", dir=".")).resolve()
print("experiment directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using i64 = int64_t;
using U = uint64_t;
using S6 = array<int,6>;
using E5 = array<i64,5>;
constexpr int ps[] = {2,3,5,7,11,13,17,19,23,29,31};
int qr[32][32], C[36][8], val[35][11];
U bit(int j){ return U(1)<<j; }
int top(U x){ return 63-__builtin_clzll(x); }
U nextmask(U x){ U a=x&-x,b=x+a; return b+((x^b)/a>>2); }
struct Basis {
    U row[64]={}; int n=0;
    void put(U x){
        while(x){int i=top(x); if(!row[i]){row[i]=x; ++n; return;} x^=row[i];}
    }
    U reduce(U x) const {
        for(int i=14;i>=0;--i) if(x&bit(i)) x^=row[i];
        return x;
    }
};
struct Model { i64 c,A,B; E5 e; };
Model model(const S6& s){
    Model best{}; tuple<i64,i64,int> key{INT64_MAX,0,0};
    for(int c:s){
        i64 A=1,B=1;
        int neg=0;
        for(int x:s) if(x<c) ++neg;
        for(int h=0;h<11;++h){
            int sm=0,m=0;
            for(int x:s) if(x!=c){int v=val[abs(x-c)][h];sm+=v;m=max(m,v);}
            int a=m+((sm-m)&1);
            for(int j=0;j<a;++j) A*=ps[h];
            for(int j=0;j<(5*a-sm)/2;++j) B*=ps[h];
        }
        if(neg&1) A=-A;
        E5 e{}; int j=0; i64 mx=0;
        for(int x:s) if(x!=c){assert(A%(x-c)==0);e[j++]=-A/(x-c);}
        sort(e.begin(),e.end()); for(auto v:e)mx=max(mx,i64(abs(v)));
        auto k=make_tuple(mx,B,c);
        if(k<key){key=k;best={c,A,B,e};}
    }
    return best;
}
int cls(i64 z,int p){
    assert(z);
    if(p==2){
        int n=__builtin_ctzll(U(z)); int u=int((z/(i64(1)<<n))&7);
        return 4*(n&1)+2*(u==3||u==5)+(u%4==3);
    }
    int n=0; while(z%p==0){z/=p;n^=1;}
    int u=int(z%p); if(u<0)u+=p;
    return 2*n+!qr[p][u];
}
int vp(i64 z,int p){
    assert(z);
    int n=0;while(z%p==0){z/=p;++n;}return n;
}
struct Bound { int rank,dim,eq,missing; };
Bound descent(const Model& m){
    const auto& e=m.e;
    vector<int> bad;
    for(int p:ps){
        bool b=(p==2);
        for(int i=0;i<5;++i)for(int j=0;j<i;++j)b|=(e[i]-e[j])%p==0;
        if(b)bad.push_back(p);
    }
    // Outside 2 and divisors of root differences the split Kummer
    // coordinates have even valuation. All these primes are <= 31:
    // e_i-e_j = A*(s_i-s_j)/((s_i-c)*(s_j-c)).
    // Use all FOUR independent valuation coordinates at every bad prime,
    // without assuming that isolated components have even valuation.
    int dim=2+4*int(bad.size()), missing=0;
    Basis eq;
    for(int p:bad){
        int w=p==2?3:2, goal=p==2?6:4;
        Basis L;
        for(int i=0;i<5;++i){
            U v=0;int diag=0;
            for(int j=0;j<5;++j)if(i!=j){
                int z=cls(e[i]-e[j],p); diag^=z; v|=U(z)<<(w*j);
            }
            L.put(v|(U(diag)<<(w*i)));
        }
        U D=0; for(int j=0;j<5;++j)D|=U(cls(-e[j],p))<<(w*j);
        L.put(D);
        auto tryx=[&](i64 n,i64 den){
            int a=cls(den,p), par=0;U v=0;
            for(int i=0;i<5;++i){
                i64 t=n-den*e[i]; if(!t)return;
                int z=cls(t,p)^a;par^=z;v|=U(z)<<(w*i);
            }
            if(!par)L.put(v);
        };
        if(p==2 && L.n<goal)for(int d:{2,4})for(int i:{1,3,5,7})tryx(i,d);
        for(int i=0;i<5 && L.n<goal;++i){
            int depth=0;
            for(int j=0;j<5;++j)if(i!=j)depth=max(depth,vp(e[i]-e[j],p));
            i64 pk=1;
            for(int k=0;k<depth+4 && L.n<goal;++k,pk*=p){
                if(p==2)for(int a:{1,3,5,7})tryx(e[i]+pk*a,1);
                else for(int a=1;a<p;++a)tryx(e[i]+pk*a,1);
            }
        }
        if(L.n<goal){
            int lim=p==2?8:p, step=p==2?2:1, start=p==2?1:0;
            for(int b=start;b<lim && L.n<goal;b+=step)
            for(int d=start;d<lim && L.n<goal;d+=step){
                int dis=((b*b-4*d)%p+p)%p;
                if(p!=2 && (!dis||qr[p][dis]))continue;
                int par=0;U v=0;
                for(int i=0;i<5;++i){
                    int z=cls(e[i]*e[i]+b*e[i]+d,p);par^=z;v|=U(z)<<(w*i);
                }
                if(par)continue;
                if(p==2){
                    int a0=1,a1=0;
                    for(auto r:e){
                        int t=int((-r*a0-d*a1)&7);
                        a1=int((a0-(r+b)*a1)&7);a0=t;
                    }
                    bool sq=false;
                    for(int i=0;i<8;++i)for(int j=0;j<8;++j)
                        if(((i*i-d*j*j)&7)==a0 && ((2*i*j-b*j*j)&7)==a1)sq=true;
                    if(!sq)continue;
                }
                L.put(v);
            }
        }
        assert(L.n<=goal);
        if(L.n!=goal){++missing;continue;}
        vector<U> cols;
        int minus=cls(-1,p);
        for(int start:{1,3}){
            U v=0; for(int j=start;j<5;++j)v|=U(minus)<<(w*j);
            cols.push_back(L.reduce(v));
        }
        for(int ell:bad){
            int z=cls(ell,p);
            for(int j=1;j<5;++j)cols.push_back(L.reduce(U(z)|(U(z)<<(w*j))));
        }
        for(int j=0;j<5*w;++j){
            U v=0;for(int k=0;k<dim;++k)v|=((cols[k]>>j)&1)<<k;
            eq.put(v);
        }
    }
    int r=dim-eq.n-4;
    assert(r>=0);
    return {r,dim,eq.n,missing};
}
int sixrank(const S6& s){
    int r=0;for(int i=0;i<6;++i)r+=C[s[i]][i+1];return r;
}
int main(){
    for(int p:ps)for(int i=1;i<p;++i)qr[p][i*i%p]=1;
    for(int n=1;n<35;++n)for(int j=0;j<11;++j)val[n][j]=vp(n,ps[j]);
    C[0][0]=1;
    for(int n=1;n<36;++n){C[n][0]=1;for(int k=1;k<=7;++k)C[n][k]=C[n-1][k-1]+C[n-1][k];}
    auto chk=descent(model({0,1,8,11,19,23}));
    assert(chk.rank==1 && chk.missing==0);
    cout<<"Table 1 target sextet check: unrestricted global dimension "<<chk.dim
        <<", independent equations "<<chk.eq<<", rank bound "<<chk.rank<<endl;
    ofstream out("rank.tsv");
    vector<uint8_t> six(C[35][6],255);
    map<int,int> rh,mh;
    int count=0,lastdur=0,maxd=0;
    auto clk=chrono::steady_clock::now();
    for(U t=31;t<bit(34);t=nextmask(t)){
        S6 s{};U x=t;int i=1,g=0;
        while(x){int j=1+__builtin_ctzll(x);s[i++]=j;g=gcd(g,j);x&=x-1;}
        int d=s[5];
        if(d>maxd){
            maxd=d;
            int sec=chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-clk).count();
            if(sec-lastdur>=15){out.flush();cout<<"starting span "<<d<<" after "<<count<<" classes; "<<sec<<"s"<<endl;lastdur=sec;}
            if(sec>210){cout<<"time cutoff, completed spans < "<<d<<endl;break;}
        }
        if(g!=1)continue;
        S6 rev;for(int j=0;j<6;++j)rev[j]=d-s[5-j];
        if(rev<s)continue;
        auto m=model(s);auto r=descent(m);
        ++count;++rh[r.rank];++mh[r.missing];
        out<<((t<<1)|1)<<'\t'<<r.rank<<'\t'<<r.dim<<'\t'<<r.eq
           <<'\t'<<m.c<<'\t'<<m.A<<'\t'<<m.B;
        for(auto e:m.e)out<<'\t'<<e;
        out<<'\n';
        for(const auto& a:{s,rev})for(int h=1;h*d<35;++h)
        for(int b=0;b+h*d<35;++b){
            S6 q;for(int j=0;j<6;++j)q[j]=b+h*a[j];
            auto& z=six[sixrank(q)];assert(z==255||z==r.rank);z=r.rank;
        }
    }
    out.close();
    cout<<"canonical sextets "<<count<<"; rank upper bounds:";
    for(auto [r,n]:rh)cout<<" "<<r<<":"<<n;
    cout<<"\nnumber of local images skipped per class:";
    for(auto [r,n]:mh)cout<<" "<<r<<":"<<n;
    int filled=count_if(six.begin(),six.end(),[](int r){return r!=255;});
    cout<<"\naffine sextets assigned "<<filled<<" / "<<six.size()<<endl;
    map<int,int> minrank,nanchors;
    for(U t=63;t<bit(34);t=nextmask(t)){
        int s[7]={};U x=t;int i=1;
        while(x){s[i++]=1+__builtin_ctzll(x);x&=x-1;}
        int best=255,ones=0;
        for(int k=0;k<7;++k){
            S6 q;int j=0;for(int l=0;l<7;++l)if(l!=k)q[j++]=s[l];
            int r=six[sixrank(q)];best=min(best,r);ones+=r<=1;
        }
        ++minrank[best];++nanchors[ones];
    }
    cout<<"minimum known bound among the seven sextets (255=none computed):";
    for(auto [r,n]:minrank)cout<<" "<<r<<":"<<n;
    cout<<"\nnumber of rank-at-most-one anchors per normalized seven:";
    for(auto [r,n]:nanchors)cout<<" "<<r<<":"<<n;
    cout<<endl;
}
'''
cc = next((shutil.which(x) for x in ("c++", "g++", "clang++") if shutil.which(x)), None)
if cc is None:
    print("No C++ compiler available; global descent not run.")
else:
    build = subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", "descent"],
                           input=src, text=True, cwd=work, capture_output=True)
    if build.returncode:
        print(build.stderr[:4000])
    else:
        subprocess.run(["./descent"], cwd=work, check=True, timeout=276)
```
