```python
from pathlib import Path
import subprocess, time

work = Path("/tmp/sgs_adjacent_65jdz3zg")
exe = work / "adjscan"
cpp = r'''
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Z = mpz_class;
using V = vector<Z>;
using M = vector<V>;

Z fac(int n) { Z z; mpz_fac_ui(z.get_mpz_t(),n); return z; }
Z binom(int n,int k) { Z z; mpz_bin_uiui(z.get_mpz_t(),n,k); return z; }
Z det(M a) {
    int r=a.size(),sign=1;
    Z prev=1,z;
    for(int p=0;p<r-1;p++) {
        if(a[p][p]==0) {
            int k=p+1;
            while(k<r && a[k][p]==0) k++;
            if(k==r) return 0;
            swap(a[k],a[p]); sign=-sign;
        }
        for(int i=p+1;i<r;i++) for(int j=p+1;j<r;j++) {
            z=a[p][p]*a[i][j];
            mpz_submul(z.get_mpz_t(),a[i][p].get_mpz_t(),a[p][j].get_mpz_t());
            mpz_divexact(a[i][j].get_mpz_t(),z.get_mpz_t(),prev.get_mpz_t());
        }
        prev=a[p][p];
    }
    return sign*a.back().back();
}

int main(int argc,char **argv) {
    assert(argc==5);
    int kind=atoi(argv[1]),r=atoi(argv[2]),s=atoi(argv[3]),L=atoi(argv[4]);
    vector<int> J(r);
    for(int j=0;j<r;j++)
        J[j]=kind==2 ? r+j+(j>=r-2?L:0) : s+j+(4<=j && j<=7?L:0);
    sort(J.begin(),J.end());
    int D=0,N=r-1+J.back();
    Z scale=1,edge=1;
    vector<bool> used(N+1,false);
    M ratios(r,V(r)),A(r,V(r));
    for(int j=0;j<r;j++) {
        D+=j+J[j]; scale*=fac(J[j]);
        for(int k=0;k<j;k++) edge*=J[j]-J[k];
        Z w=1;
        for(int i=0;i<r;i++) {
            used[i+J[j]]=true; ratios[i][j]=w; w*=J[j]+i+1;
        }
    }
    edge*=scale;
    assert(D%2==0);
    int d=D/2;
    V b(N+1),v(d+1),newton(d+1);
    // M(u,u+1) = Q(u(u+1)), with Q integral of degree at most d.
    for(int u=0;u<=d;u++) {
        for(int n=0;n<=N;n++) if(used[n]) b[n]=binom((n+1)*(u+1)-1,n);
        for(int i=0;i<r;i++) for(int j=0;j<r;j++)
            A[i][j]=b[i+J[j]]*ratios[i][j];
        v[u]=scale*det(A);
    }
    assert(v[0]==edge);
    for(int h=0;h<=d;h++) {
        newton[h]=v[0];
        for(int i=0;i<d-h;i++) {
            v[i]=v[i+1]-v[i];
            unsigned long den=(h+1UL)*(2*i+h+2);
            mpz_divexact_ui(v[i].get_mpz_t(),v[i].get_mpz_t(),den);
        }
    }
    V q(1,newton[d]);
    for(int i=d-1;i>=0;i--) {
        long x=(long)i*(i+1);
        q.emplace_back(0);
        for(int k=(int)q.size()-1;k>0;k--) q[k]=q[k-1]-x*q[k];
        q[0]=newton[i]-x*q[0];
    }
    V c(d+1);
    // Undo the substitution: M(t,1)=sum_j q_j t^j (1-t)^(D-2j).
    for(int j=0;j<=d;j++) {
        Z w=1;
        for(int h=0;h<=d-j;h++) {
            if(h%2) mpz_submul(c[j+h].get_mpz_t(),q[j].get_mpz_t(),w.get_mpz_t());
            else mpz_addmul(c[j+h].get_mpz_t(),q[j].get_mpz_t(),w.get_mpz_t());
            w*=D-2*j-h;
            mpz_divexact_ui(w.get_mpz_t(),w.get_mpz_t(),h+1);
        }
    }
    assert(c[0]==edge);
    for(int t: {1,3}) {
        for(int n=0;n<=N;n++) if(used[n]) {
            b[n]=1;
            for(int h=1;h<=n;h++) b[n]*=n+1+(t-1)*h;
        }
        for(int i=0;i<r;i++) for(int j=0;j<r;j++) A[i][j]=b[i+J[j]];
        Z z=0;
        for(int k=D;k>=0;k--) z=t*z+c[min(k,D-k)];
        assert(z==det(A));
    }
    V diagonal(d+1);
    diagonal[0]=1; int degree=0;
    for(int i=0;i<r;i++) {
        int n=i+J[i];
        for(int h=1;h<=n;h++) {
            for(int k=min(d,++degree);k>=1;k--) {
                diagonal[k]*=n+1-h;
                mpz_addmul_ui(diagonal[k].get_mpz_t(),diagonal[k-1].get_mpz_t(),h);
            }
            diagonal[0]*=n+1-h;
        }
    }
    int pos=0,rises=0,min_k=1,below=0;
    for(int k=0;k<=d;k++) {
        if(c[k]>0) pos++;
        if(k && c[k]>c[k-1]) rises++;
        if(k && c[k]*diagonal[min_k]<c[min_k]*diagonal[k]) min_k=k;
        if(c[k]*diagonal[0]<edge*diagonal[k]) below++;
        if(c[k]<0) {
            cout<<"NEGATIVE I=0.."<<r-1<<" J=";
            for(int x:J) cout<<x<<",";
            cout<<" k="<<k<<" coefficient="<<c[k]<<endl;
            break;
        }
    }
    auto rel=[&](int k)->Z { return (1000000*c[k]*diagonal[0])/(edge*diagonal[k]); };
    cout<<"kind,r,s,L="<<kind<<","<<r<<","<<s<<","<<L<<" D="<<D
        <<" halfpos="<<pos<<"/"<<d+1<<" rises="<<rises<<"/"<<d
        <<" R_below_edge="<<below<<" minInteriorK="<<min_k
        <<" relPpm(min,quarter,center)="<<rel(min_k)<<","<<rel(D/4)<<","<<rel(d)
        <<" centerMod="<<c[d]%1000000007<<endl;
    if(kind==4 && s==0 && L==16) {
        mpq_class ratio(c[1],edge); ratio.canonicalize();
        cout<<"exact c1/c0="<<ratio<<endl;
    }
}
'''
build = subprocess.run(["c++","-x","c++","-","-O2","-std=c++17","-o",str(exe),"-lgmpxx","-lgmp"],
                       input=cpp,text=True,capture_output=True)
if build.returncode:
    print(build.stderr)
else:
    for kind,r,s,L in ([(4,12,s,L) for s in (0,12,48) for L in (16,32,64,128)]
                        + [(2,12,0,L) for L in (144,288)]):
        start=time.monotonic()
        result=subprocess.run([str(exe),*map(str,(kind,r,s,L))],capture_output=True,text=True,check=True)
        print(result.stdout.strip(),"seconds",round(time.monotonic()-start,2),flush=True)
```
