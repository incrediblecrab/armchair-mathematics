```python
from pathlib import Path
import subprocess, tempfile

work = Path(tempfile.mkdtemp(prefix="lis-plateau-", dir=".")).resolve()
print("checkpoint directory:", work.name, flush=True)
src = r'''
#include <gmpxx.h>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Z = mpz_class;
const int S = 4841;
vector<int> keep(S+1);
vector<Z> central(S+1);
void check(bool b, const char* msg) { if (!b) { cerr << msg << endl; exit(2); } }
string file(int k) { return "col"+to_string(k)+".bin"; }
struct Step { int dst, shift, cnt=0, idx[5], coef[5]; };

// Split Gessel's Gram determinant into its cosine and sine Gram blocks.
// Their Jacobi weights on y=2cos(theta) are Chebyshev weights. In each
// block expand the averaged monic characteristic polynomial in its monic
// orthogonal basis R_j. For block size N, c=a+b+1, lambda_j=j(j+c),
// the constant part of z*d/dz is diagonal, lambda_j-lambda_N.
// Its z part acts by (y*y-4)*d/dy-N*y. Tensor the two block equations.
// The top/top component is the product of the normalized Gram determinants.
void column(int k) {
    int N=(k+1)/2, M=k/2, odd=k%2, c=odd?0:1, e=odd?2:1;
    auto id=[&](int j,int l){return j*(M+1)+l;};
    vector<Step> steps[2];
    for(int parity=0;parity<2;++parity)
      for(int j=0;j<=N;++j) for(int l=0;l<=M;++l) {
        if(odd && ((parity+N+M-j-l)&1)) continue;
        if(!odd && (l>j || (l==j && parity))) continue;
        Step s{}; s.dst=id(j,l);
        s.shift=(N-j)*(N+j+c)+(M-l)*(M+l+e);
        auto term=[&](int h,int t,int w) {
            if(!odd && h<t) {
                // Reflection is used only for a diagonal destination at even order.
                check(!((parity+1+h+t)&1),"unexpected reflection sign");
                swap(h,t);
            }
            int v=id(h,t);
            for(int i=0;i<s.cnt;++i) if(s.idx[i]==v) {s.coef[i]+=w;return;}
            s.idx[s.cnt]=v; s.coef[s.cnt++]=w;
        };
        if(j>0) term(j-1,l,N-j+1);
        if(j<N) term(j+1,l,(j+1+c+N)*((odd && j==0)?2:1));
        if(l>0) term(j,l-1,M-l+1);
        if(l<M) term(j,l+1,l+1+e+M);
        if(!odd && l==0 && j>0) term(j,l,N+1);
        check(s.cnt>0,"empty transition");
        steps[parity].push_back(s);
      }
    vector<Z> a((N+1)*(M+1)),b(a.size());
    a[id(N,M)]=1;
    FILE* out=fopen("current.tmp","wb"); check(out,"open column");
    for(int r=0;r<=2*S;++r) {
        if(r) {
            for(const auto& s:steps[r&1]) {
                auto dest=b[s.dst].get_mpz_t();
                mpz_mul_ui(dest,a[s.idx[0]].get_mpz_t(),s.coef[0]);
                for(int h=1;h<s.cnt;++h)
                    mpz_addmul_ui(dest,a[s.idx[h]].get_mpz_t(),s.coef[h]);
                if(s.shift) {
                    int g=gcd(r,s.shift), den=(r+s.shift)/g;
                    check(mpz_tdiv_q_ui(dest,dest,den)==0,"nonintegral Jacobi step");
                    if(r!=g) mpz_mul_ui(dest,dest,r/g);
                }
            }
            a.swap(b);
        }
        if(!(r&1) && keep[r/2]) {
            int n=r/2; Z u, rem;
            mpz_tdiv_qr(u.get_mpz_t(),rem.get_mpz_t(),a[id(N,M)].get_mpz_t(),
                        central[n].get_mpz_t());
            check(rem==0 && u>0,"bad central-binomial normalization");
            if(k==1) check(u==1,"width one");
            if(k==2) check(u*(n+1)==central[n],"Catalan");
            if(n<=k && n<=10) { Z f; mpz_fac_ui(f.get_mpz_t(),n); check(f==u,"factorial"); }
            if(n==6) { const int U[]={0,1,132,513,694,719,720};
                        check(u==U[min(k,6)],"paper row 6"); }
            check(mpz_out_raw(out,u.get_mpz_t())>0,"write column");
        }
    }
    check(fclose(out)==0 && rename("current.tmp",file(k).c_str())==0,"finish column");
}
vector<Z> widths(int k) {
    vector<Z> v(S+1); Z prev;
    FILE* a=fopen(file(k).c_str(),"rb"),*b=k>1?fopen(file(k-1).c_str(),"rb"):nullptr;
    check(a && (k==1 || b),"missing column");
    for(int s=0;s<=S;++s) if(keep[s]) {
        check(mpz_inp_raw(v[s].get_mpz_t(),a)>0,"read column");
        if(b) check(mpz_inp_raw(prev.get_mpz_t(),b)>0,"read previous column");
        else prev=(s==0);
        v[s]-=prev;
    }
    fclose(a); if(b) fclose(b); return v;
}
struct Range {
    int m,G,cross=-1,recross=0;
    vector<Z> A,B;
    Range(int m,int G):m(m),G(G),A(G+1),B(G+1){}
};
void scan(int k) {
    vector<Range> rs; for(int t:{8,10,11}) rs.emplace_back(t*k*k,2*t*k);
    for(int i=1;i<=k;++i) {
        int j=2*k-i; auto p=widths(i); vector<Z> other;
        if(i!=j) other=widths(j);
        const auto& q=i==j?p:other;
        for(auto& h:rs) for(int g=0;g<=h.G;++g) {
            int m=h.m,n=m+g;
            auto add=[](Z& z,const Z& a,const Z& b){
                mpz_addmul(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());};
            add(h.A[g],p[m-1],q[n+1]); add(h.B[g],p[m],q[n]);
            if(i!=j) { add(h.A[g],q[m-1],p[n+1]); add(h.B[g],q[m],p[n]); }
        }
        if(i==k-1) {
            auto mid=widths(k);
            for(auto& h:rs) for(int g=0;g<=h.G;++g) {
                int m=h.m,n=m+g;
                bool over=p[m]*q[n]>mid[m]*mid[n];
                if(over && h.cross<0) h.cross=g;
                if(!over && h.cross>=0) ++h.recross;
            }
        }
    }
    Z scale("1000000000000000");
    for(auto& h:rs) {
        int at[2]={-1,-1}, downs=0, ties=0, neg=0, zero=0;
        vector<Z> D(h.G+1);
        for(int g=0;g<=h.G;++g) {
            D[g]=h.A[g]-h.B[g];
            if(D[g]<0 && !neg++)
                cout<<"WITNESS m,n,d,A,B "<<h.m<<" "<<h.m+g<<" "<<2*k<<" "
                    <<h.A[g]<<" "<<h.B[g]<<endl;
            if(D[g]==0) ++zero;
            int side=(h.cross>=0 && g>=h.cross), old=at[side];
            if(old<0 || D[g]*h.B[old]<D[old]*h.B[g]) at[side]=g;
            if(g) {Z x=D[g]*h.B[g-1]-D[g-1]*h.B[g]; downs+=(x<0); ties+=(x==0);}
        }
        cout<<"k,m,G,cross,recross,negative,zero,downsteps,tiesteps "
            <<k<<" "<<h.m<<" "<<h.G<<" "<<h.cross<<" "<<h.recross<<" "
            <<neg<<" "<<zero<<" "<<downs<<" "<<ties;
        for(int g:at) if(g>=0) {
            Z f=D[g]*scale/h.B[g];
            cout<<" | min_gap,floor(1e15*D/B) "<<g<<" "<<f;
        } else cout<<" | empty";
        cout<<endl;
    }
}
int main() {
    for(int i=0;i<=10;++i) keep[i]=1;
    for(int k:{18,19,20}) for(int t:{8,10,11})
        for(int s=t*k*k-1;s<=t*k*k+2*t*k+1;++s) keep[s]=1;
    central[0]=1;
    for(int i=1;i<=S;++i) central[i]=central[i-1]*(4*i-2)/i;
    auto start=chrono::steady_clock::now();
    for(int k=1;k<=39;++k) {
        FILE* f=fopen(file(k).c_str(),"rb");
        if(f) {fclose(f);continue;}
        column(k);
        int sec=chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-start).count();
        if(k%5==0 || k==39 || sec>230) cout<<"finished width "<<k<<" seconds "<<sec<<endl;
        if(sec>235) return 75;
    }
    for(int k:{18,19,20}) scan(k);
}
'''
(work/"scan.cc").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","scan.cc","-lgmpxx","-lgmp","-o","scan"],
               cwd=work, check=True)
result = subprocess.run(["./scan"], cwd=work)
print("scan exit:", result.returncode, flush=True)
if result.returncode == 0:
    for name in ["scan", "scan.cc"]+[f"col{k}.bin" for k in range(1,40)]:
        (work/name).unlink()
    work.rmdir()
```
