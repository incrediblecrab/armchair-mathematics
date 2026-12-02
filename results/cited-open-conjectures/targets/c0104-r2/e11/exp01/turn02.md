```python
import os, shutil, subprocess, tempfile
from pathlib import Path
from time import monotonic

work = Path(tempfile.mkdtemp(prefix=".sgs_bordered_", dir=".")).resolve()
print("work:", work, flush=True)
src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Z = mpz_class;
using V = std::vector<Z>;
using Mat = std::vector<V>;
using Jet = std::array<Z,3>;
using namespace std;
void addmul(Z& a,const Z& b,const Z& c){mpz_addmul(a.get_mpz_t(),b.get_mpz_t(),c.get_mpz_t());}
void submul(Z& a,const Z& b,const Z& c){mpz_submul(a.get_mpz_t(),b.get_mpz_t(),c.get_mpz_t());}
void exact(Z& a,const Z& b){mpz_divexact(a.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());}
Z gcdz(const Z& a,const Z& b){Z c;mpz_gcd(c.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return c;}
Mat zeros(int n){return Mat(n,V(n));}
Mat mm(const Mat& a,const Mat& b){
    int n=a.size();Mat c=zeros(n);
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)for(int k=0;k<n;++k)addmul(c[i][j],a[i][k],b[k][j]);
    return c;
}
Jet entry(int n,int y){
    Jet w{1,0,0};
    for(int h=1;2*h<n;++h){
        long f=long(h)*(n-h)+long(n-2*h)*(n-2*h)*y;
        w[2]=f*w[2]+n*w[1]+w[0];w[1]=f*w[1]+n*w[0];w[0]*=f;
    }
    if(n%2==0){long f=n/2;w[2]=f*w[2]+w[1];w[1]=f*w[1]+w[0];w[0]*=f;}
    return w;
}
pair<Z,Mat> adjdet(Mat a){
    int n=a.size();
    V row(n),col(n); Z scale=1;
    for(int i=0;i<n;++i){
        for(int j=0;j<n;++j)row[i]=gcdz(row[i],a[i][j]);
        if(row[i]==0)throw runtime_error("singular row");
        for(int j=0;j<n;++j)exact(a[i][j],row[i]);
        scale*=row[i];
    }
    for(int j=0;j<n;++j){
        for(int i=0;i<n;++i)col[j]=gcdz(col[j],a[i][j]);
        if(col[j]==0)throw runtime_error("singular column");
        for(int i=0;i<n;++i)exact(a[i][j],col[j]);
        scale*=col[j];
    }
    for(int i=0;i<n;++i){a[i].resize(2*n);a[i][n+i]=1;}
    Z prev=1; int sign=1;
    for(int k=0;k<n;++k){
        if(!sgn(a[k][k])){
            int h=k+1;while(h<n&&!sgn(a[h][k]))++h;
            if(h==n)throw runtime_error("singular interpolation node");
            swap(a[h],a[k]);sign=-sign;
        }
        const Z& pivot=a[k][k];
        for(int i=0;i<n;++i)if(i!=k){
            const Z& f=a[i][k];
            for(int j=k+1;j<2*n;++j){
                Z& w=a[i][j];
                if(w==0 && (f==0 || a[k][j]==0))continue;
                w*=pivot;submul(w,f,a[k][j]);exact(w,prev);
            }
        }
        prev=pivot;
    }
    scale*=sign; Mat S=zeros(n);
    for(int i=0;i<n;++i){
        Z b=scale;exact(b,col[i]);
        for(int j=0;j<n;++j){Z c=b;exact(c,row[j]);S[i][j]=a[i][n+j]*c;}
    }
    return {prev*scale,std::move(S)};
}
struct Case{
    int r,s,n,D;vector<int>L,M;
    Case(int R,int S):r(R),s(S),n(r-1),D(n*s){
        for(int k=0;k<n;++k){
            L.push_back(k+r*(3*k>=n));M.push_back(k+2*r*(3*k>=2*n));D+=L.back()+M.back();
        }
    }
    V node(int y)const{
        vector<Jet> E(1);
        for(int k=1;k<=s+L.back()+M.back();++k)E.push_back(entry(k,y));
        Mat A=zeros(n),B=zeros(n),C=zeros(n);
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            const auto& w=E[s+L[i]+M[j]];A[i][j]=w[0];B[i][j]=w[1];C[i][j]=w[2];
        }
        auto [d0,T]=adjdet(std::move(A));
        Z g=abs(d0);
        for(auto& row:T)for(auto& x:row)g=gcdz(g,x);
        for(auto& row:T)for(auto& x:row)exact(x,g);
        Z den=d0;exact(den,g);
        Mat TB=mm(T,B),U=mm(TB,T); Z tr=0;
        for(int i=0;i<n;++i)tr+=TB[i][i];
        // adj(A(0)) = g*T; adj'(A)(0) = g/den * (tr*T - T*B*T).
        Z h=gcdz(g,den),gn=g,dd=den;exact(gn,h);exact(dd,h);
        Z ct=0,bt=0;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            Z& w=U[i][j];w=tr*T[i][j]-w;
            exact(w,dd);w*=gn;
            addmul(ct,T[i][j],C[j][i]);addmul(bt,w,B[j][i]);
        }
        if(mpz_odd_p(bt.get_mpz_t()))throw runtime_error("nonintegral Taylor term");
        Z d1=g*tr,d2=g*ct+bt/2;
        V out{d0};
        for(int p=1;p<s;++p){
            int q=s-p;
            Z b0=0,b1=0,b2=0;
            for(int i=0;i<n;++i){
                Z Tu=0,Tu1=0,Uu=0;
                for(int j=0;j<n;++j){
                    const auto& u=E[p+L[j]];
                    addmul(Tu,T[i][j],u[0]);addmul(Tu1,T[i][j],u[1]);addmul(Uu,U[i][j],u[0]);
                }
                const auto& v=E[q+M[i]];
                addmul(b0,v[0],Tu);addmul(b1,v[1],Tu);addmul(b1,v[0],Tu1);addmul(b2,v[0],Uu);
            }
            out.emplace_back(d1-g*b0);out.emplace_back(d2-g*b1-b2);
        }
        return out;
    }
};
V interp(V val,int d){
    if(int(val.size())<d+2)throw runtime_error("missing spare node");
    Z spare=val[d+1],fac=1; V c(d+1);
    for(int k=0;k<=d;++k){
        if(k)fac*=k;
        if(!mpz_divisible_p(val[0].get_mpz_t(),fac.get_mpz_t()))throw runtime_error("Newton division");
        c[k]=val[0];exact(c[k],fac);
        for(int j=0;j<d-k;++j)val[j]=val[j+1]-val[j];
    }
    V a(d+1);a[0]=c[d];
    for(int k=d-1;k>=0;--k){
        for(int j=d-k;j>0;--j)a[j]=a[j-1]-k*a[j];
        a[0]=c[k]-k*a[0];
    }
    Z at=0;for(int j=d;j>=0;--j)at=at*(d+1)+a[j];
    if(at!=spare)throw runtime_error("spare interpolation node");
    return a;
}
V monomials(const V& a,int m){
    int d=m/2;V b(d+1);b[0]=a[0];
    // After step i the reciprocal polynomial has degree 2*i.
    for(int i=1;i<=d;++i){
        b[i]=2*b[i-1]+a[i];if(i>=2)b[i]+=2*b[i-2];
        for(int j=i-1;j>=1;--j){
            b[j]+=2*b[j-1];if(j>=2)b[j]+=b[j-2];
        }
    }
    if(m%2)for(int j=d;j>=1;--j)b[j]+=b[j-1];
    return b;
}
int main(int argc,char**argv){
    if(argc<4)return 2;
    Case c(atoi(argv[1]),atoi(argv[2]));
    int N=(c.D-c.n)/2+2;
    string mode=argv[3];
    if(mode=="probe"){
        for(int y: {0,N/2,N-1}){
            auto t=chrono::steady_clock::now();auto v=c.node(y);
            cout<<"probe r,s,y="<<c.r<<","<<c.s<<","<<y<<" ms="
                <<chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-t).count()
                <<" leading residue="<<mpz_fdiv_ui(v[0].get_mpz_t(),1000000007)<<endl;
        }
        return 0;
    }
    vector<V> cols(1+2*(c.s-1));
    for(int y=0;y<N;++y){
        V out=c.node(y);for(size_t k=0;k<out.size();++k)cols[k].push_back(std::move(out[k]));
    }
    array<long,3> pos{},zero{},negative{},auxneg{};
    for(int k=0;k<(int)cols.size();++k){
        int p=(k+1)/2,h=k==0?0:1+(k-1)%2,t=c.n+h,m=c.D-t;
        auto a=interp(std::move(cols[k]),m/2);
        for(const auto& z:a)auxneg[h]+=(z<0)*(k==0?c.s-1:1);
        auto b=monomials(a,m);
        for(int v=0;v<=m/2;++v){
            long mult=(2*v==m?1:2)*(k==0?c.s-1:1);
            if(b[v]>0)pos[h]+=mult;else if(b[v]==0)zero[h]+=mult;else{
                negative[h]+=mult;
                cout<<"CANDIDATE r,s,p,t,u,v,c "<<c.r<<" "<<c.s<<" "<<max(1,p)<<" "
                    <<t<<" "<<m-v<<" "<<v<<" "<<b[v]<<endl;
                return 3;
            }
            if(c.r==8 && c.s==2 && h==2 && v==9)cout<<"reference = "<<b[v]<<endl;
        }
    }
    cout<<"r,s,D,nodes="<<c.r<<","<<c.s<<","<<c.D<<","<<N;
    for(int h=0;h<3;++h){
        if(pos[h]+zero[h]+negative[h]!=(c.s-1)*(c.D-c.n-h+1))throw runtime_error("count");
        cout<<" [+,0,-; aux-] "<<pos[h]<<","<<zero[h]<<","<<negative[h]<<";"<<auxneg[h];
    }
    cout<<endl;
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler, "no C++ compiler"
source = work/"scan.cpp"
source.write_text(src)
exe = work/"scan"
build = subprocess.run([compiler,"-std=c++17","-O3",str(source),"-lgmpxx","-lgmp","-o",str(exe)],
                       capture_output=True,text=True)
if build.returncode:
    raise RuntimeError(build.stderr[:4000])
for r,s,mode in [(8,2,"scan"),(16,2,"scan"),(16,16,"scan"),(16,32,"scan"),
                 (24,2,"probe"),(24,24,"probe"),(24,48,"probe")]:
    t=monotonic()
    proc=subprocess.run([str(exe),str(r),str(s),mode],check=False)
    print("seconds:",round(monotonic()-t,2),flush=True)
    if proc.returncode:
        break
```
