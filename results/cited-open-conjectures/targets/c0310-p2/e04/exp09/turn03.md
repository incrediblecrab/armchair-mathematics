```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from time import monotonic

cpp = r'''
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Z=mpz_class;
using V=vector<Z>;
using M=vector<V>;

Z fact(int n) { Z x; mpz_fac_ui(x.get_mpz_t(),n); return x; }

Z det(M &a) {
    int r=a.size(),sg=1;
    Z prev=1,z;
    for(int p=0;p<r-1;++p) {
        if(a[p][p]==0) {
            int k=p+1;
            while(k<r && a[k][p]==0) ++k;
            if(k==r) return 0;
            swap(a[p],a[k]); sg=-sg;
        }
        for(int i=p+1;i<r;++i) for(int j=p+1;j<r;++j) {
            mpz_mul(z.get_mpz_t(),a[p][p].get_mpz_t(),a[i][j].get_mpz_t());
            mpz_submul(z.get_mpz_t(),a[i][p].get_mpz_t(),a[p][j].get_mpz_t());
            mpz_divexact(a[i][j].get_mpz_t(),z.get_mpz_t(),prev.get_mpz_t());
        }
        prev=a[p][p];
    }
    return sg*a.back().back();
}

void scan(int kind,int r,int s,int L) {
    vector<int> J(r);
    for(int j=0;j<r;++j)
        J[j]=kind==2 ? r+j+(j>=r-2?L:0) : s+j+(4<=j && j<=7?L:0);
    sort(J.begin(),J.end());
    int D=0,N=r-1+J.back();
    Z scale=1,edge=1;
    vector<bool> used(N+1,false);
    M ratios(r,V(r)),A(r,V(r));
    for(int j=0;j<r;++j) {
        D+=j+J[j]; scale*=fact(J[j]);
        for(int k=0;k<j;++k) edge*=J[j]-J[k];
        Z w=1;
        for(int i=0;i<r;++i) {
            used[i+J[j]]=true; ratios[i][j]=w; w*=J[j]+i+1;
        }
    }
    edge*=scale;
    assert(D%2==0);
    int d=D/2;
    V b(N+1),v(d+1),newton(d+1);
    // M(u,u+1)=Q(u(u+1)); extract J[j]! from each sampled column.
    for(int u=0;u<=d;++u) {
        for(int n=0;n<=N;++n) if(used[n])
            mpz_bin_uiui(b[n].get_mpz_t(),(n+1UL)*(u+1)-1,n);
        for(int i=0;i<r;++i) for(int j=0;j<r;++j)
            A[i][j]=b[i+J[j]]*ratios[i][j];
        v[u]=scale*det(A);
    }
    assert(v[0]==edge);
    for(int h=0;h<=d;++h) {
        newton[h]=v[0];
        for(int i=0;i<d-h;++i) {
            v[i]=v[i+1]-v[i];
            unsigned long den=(h+1UL)*(2*i+h+2);
            mpz_divexact_ui(v[i].get_mpz_t(),v[i].get_mpz_t(),den);
        }
    }
    V q(1,newton[d]);
    for(int i=d-1;i>=0;--i) {
        unsigned long x=(i+1UL)*i;
        q.emplace_back(0);
        for(int k=q.size()-1;k>0;--k) q[k]=q[k-1]-x*q[k];
        q[0]=newton[i]-x*q[0];
    }
    // t^(-d) M(t,1) = sum_j q[j] (t+t^(-1)-2)^(d-j).
    // Store only nonnegative Laurent exponents, using reflection at zero.
    V p(d+2),next(d+2);
    p[0]=q[0];
    for(int j=1;j<=d;++j) {
        next[0]=2*(p[1]-p[0])+q[j];
        for(int k=1;k<=j;++k) next[k]=p[k-1]+p[k+1]-2*p[k];
        p.swap(next);
    }
    V c(d+1);
    for(int k=0;k<=d;++k) c[k]=p[d-k];
    assert(c[0]==edge);
    // Independently evaluate (8.4), not the binomial interpolation formula.
    for(int t: {1,3}) {
        for(int n=0;n<=N;++n) if(used[n]) {
            b[n]=1;
            for(int h=1;h<=n;++h) b[n]*=n+1+(t-1)*h;
        }
        for(int i=0;i<r;++i) for(int j=0;j<r;++j) A[i][j]=b[i+J[j]];
        Z z=0;
        for(int k=D;k>=0;--k) z=t*z+c[min(k,D-k)];
        assert(z==det(A));
    }
    V diag(d+1); diag[0]=1;
    int degree=0;
    for(int i=0;i<r;++i) {
        int n=i+J[i];
        for(int h=1;h<=n;++h) {
            for(int k=min(d,++degree);k>=1;--k) {
                diag[k]*=n+1-h;
                mpz_addmul_ui(diag[k].get_mpz_t(),diag[k-1].get_mpz_t(),h);
            }
            diag[0]*=n+1-h;
        }
    }
    int pos=0,rises=0,min_k=1,below=0;
    for(int k=0;k<=d;++k) {
        if(c[k]>0) ++pos;
        if(k && c[k]>c[k-1]) ++rises;
        if(k && c[k]*diag[min_k]<c[min_k]*diag[k]) min_k=k;
        if(c[k]*diag[0]<edge*diag[k]) ++below;
        if(c[k]<0) {
            cout<<"NEGATIVE I=0.."<<r-1<<" J=";
            for(int x:J) cout<<x<<",";
            cout<<" k="<<k<<" coefficient="<<c[k]<<endl;
            return;
        }
    }
    auto rel=[&](int k)->Z { return (1000000*c[k]*diag[0])/(edge*diag[k]); };
    cout<<"kind,r,s,L="<<kind<<","<<r<<","<<s<<","<<L<<" D="<<D
        <<" halfpos="<<pos<<"/"<<d+1<<" rises="<<rises<<"/"<<d
        <<" belowEdge="<<below<<" minInteriorK="<<min_k
        <<" relPpm(min,quarter,center)="<<rel(min_k)<<","<<rel(D/4)<<","<<rel(d)
        <<" centerMod="<<c[d]%1000000007;
    if(kind==4 && s==0 && L==16) {
        mpq_class ratio(c[1],edge); ratio.canonicalize();
        cout<<" exact_c1/c0="<<ratio;
    }
    cout<<endl;
}
int main(int argc,char **argv) {
    assert(argc==5);
    scan(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]),atoi(argv[4]));
}
'''
with TemporaryDirectory(prefix="sgs_adjacent_") as work:
    exe = str(Path(work) / "adjscan")
    subprocess.run(["c++","-x","c++","-","-O2","-std=c++17","-o",exe,"-lgmpxx","-lgmp"],
                   input=cpp,text=True,check=True)
    jobs = ([(4,12,s,L) for s in (0,12,48) for L in (16,32,64,128)]
            + [(2,r,0,m*r*r) for r in (12,18,24) for m in (1,2)])
    for job in jobs:
        start=monotonic()
        result=subprocess.run([exe,*map(str,job)],capture_output=True,text=True,check=True)
        print(result.stdout.strip(),"seconds",round(monotonic()-start,2),flush=True)
        if "NEGATIVE" in result.stdout:
            break
```
