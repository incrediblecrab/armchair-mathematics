```python
import os, subprocess, sys, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="sgs_blocks_"))
print("Private computation directory:", work, flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
constexpr int W=16;
using V=array<double,W>;

uint32_t pw(uint64_t a, uint32_t b, uint32_t p) {
    uint64_t z=1;
    for (;b;b>>=1,a=a*a%p) if(b&1) z=z*a%p;
    return z;
}
struct Field {
    double p, ip;
    double red(double x) const { return x-nearbyint(x*ip)*p; }
};

void fft(vector<double>& a,const vector<vector<double>>& tw,int start,Field f) {
    int l=a.size();
    for(int s=start;s<l;s*=2) {
        const double* w=tw[__builtin_ctz((unsigned)s)].data();
        for(int j=0;j<l;j+=2*s) {
            double *x=a.data()+j,*y=x+s;
            for(int h=0;h<s;h++) {
                double b=f.red(w[h]*y[h]),u=x[h];
                x[h]=f.red(u+b); y[h]=f.red(u-b);
            }
        }
    }
}
vector<vector<double>> twists(int l,int w,int p,Field f) {
    vector<vector<double>> z;
    for(int s=1;s<l;s*=2) {
        uint64_t v=1,step=pw(w,l/(2*s),p);
        vector<double> a(s);
        for(int i=0;i<s;i++,v=v*step%p) a[i]=f.red((double)v);
        z.push_back(move(a));
    }
    return z;
}
int main(int argc,char** argv) {
    int r=atoi(argv[1]); bool variant=atoi(argv[2]);
    vector<int> J(r);
    int D=r*(r-1)/2;
    for(int j=0;j<r;j++) {
        int m=(r-1)/3;
        J[j]=variant ? r+j+(r-1)*(j>=m)+(3*r+1)*(j>=2*m+1)
                     : r+j+r*(j>=r/3)+3*r*(j>=2*r/3);
        D+=J[j];
    }
    int L=1;while(L<=D)L*=2;
    vector<int> rev(L);
    for(int i=1;i<L;i++)rev[i]=rev[i/2]/2+(i%2)*(L/2);
    int nmax=J.back()+r-1,H=L/2+1, stride=((H+W-1)/W)*W;
    vector<char> need(nmax+1,0);
    for(int j:J)for(int i=0;i<r;i++)need[i+j]=1;
    vector<double> E((nmax+1)*stride),buf(L),c(nmax+1),eig(L);
    vector<V> A(r*r);
    vector<uint32_t> out(D/2+1);
    uint32_t p;
    while(cin>>p) {
        Field f{(double)p,1.0/p};
        int g=2;while(pw(g,(p-1)/2,p)==1)g++;
        uint32_t w=pw(g,(p-1)/L,p),wi=pw(w,p-2,p);
        auto tw=twists(L,w,p,f);
        for(int n=0;n<=nmax;n++)if(need[n]) {
            fill(c.begin(),c.begin()+n+1,0);c[0]=1;
            for(int h=1;h<=n;h++){
                double b=n+1-h;
                for(int k=h;k>0;k--)c[k]=f.red(b*c[k]+h*c[k-1]);
                c[0]=f.red(b*c[0]);
            }
            int q=1;while(q<=n)q*=2;
            int s=L/q;
            for(int k=0;k<q;k++)
                fill_n(buf.data()+rev[k],s,k<=n?c[k]:0.);
            fft(buf,tw,s,f);
            copy_n(buf.begin(),H,E.begin()+n*stride);
        }
        for(int h=0;h<H;h+=W) {
            for(int i=0;i<r;i++)for(int j=0;j<r;j++)
                copy_n(E.data()+(i+J[j])*stride+h,W,A[i*r+j].begin());
            V d;d.fill(1);
            for(int k=0;k<r;k++){
                // All updates are exact integer FMAs. Recenter before a partial
                // sum could reach 2^53, including for primes above 2^25.
                if(k && k%6==0 && p>(1u<<25))
                    for(int i=k;i<r;i++)for(int j=k;j<r;j++)
                        for(auto& x:A[i*r+j])x=f.red(x);
                for(int i=k;i<r;i++)for(auto& x:A[i*r+k])x=f.red(x);
                for(int t=0;t<W;t++)if(A[k*r+k][t]==0){
                    int i=k+1;while(i<r && A[i*r+k][t]==0)i++;
                    if(i==r){d[t]=0;A[k*r+k][t]=1;}
                    else{
                        for(int j=k;j<r;j++)swap(A[k*r+j][t],A[i*r+j][t]);
                        d[t]=-d[t];
                    }
                }
                V b=A[k*r+k],inv;inv.fill(1);
                for(int t=0;t<W;t++)d[t]=f.red(d[t]*b[t]);
                if(k==r-1)break;
                for(unsigned e=p-2;e;e>>=1){
                    if(e&1)for(int t=0;t<W;t++)inv[t]=f.red(inv[t]*b[t]);
                    for(int t=0;t<W;t++)b[t]=f.red(b[t]*b[t]);
                }
                for(int j=k+1;j<r;j++)for(auto& x:A[k*r+j])x=f.red(x);
                for(int i=k+1;i<r;i++){
                    V l;
                    for(int t=0;t<W;t++)l[t]=f.red(A[i*r+k][t]*inv[t]);
                    for(int j=k+1;j<r;j++)
                        for(int t=0;t<W;t++)A[i*r+j][t]-=l[t]*A[k*r+j][t];
                }
            }
            copy_n(d.begin(),min(W,H-h),eig.begin()+h);
        }
        // Reciprocity gives the other half of the roots of unity.
        uint64_t v=1,step=pw(wi,D,p);
        for(int h=1;h<L/2;h++) {
            v=v*step%p;eig[L-h]=f.red(eig[h]*f.red((double)v));
        }
        for(int i=0;i<L;i++)buf[rev[i]]=eig[i];
        fft(buf,twists(L,wi,p,f),1,f);
        double il=f.red((double)pw(L,p-2,p));
        for(int i=0;i<L;i++)buf[i]=f.red(buf[i]*il);
        for(int i=0;i<=D;i++)if(buf[i]!=buf[D-i])return 11;
        for(int i=D+1;i<L;i++)if(buf[i]!=0)return 12;
        for(int k=0;k<=D/2;k++){
            int u=(int)buf[k];out[k]=u<0?u+(int)p:u;
        }
        if(fwrite(out.data(),sizeof(uint32_t),out.size(),stdout)!=out.size())return 13;
    }
}
'''
(work/"engine.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","-march=native","-ffp-contract=off",
                str(work/"engine.cpp"),"-o",str(work/"engine")],check=True)

driver = r'''
import sys, subprocess
from pathlib import Path
from array import array
from math import prod, factorial
from time import monotonic
from sympy import isprime
sys.set_int_max_str_digits(0)
work=Path(__file__).resolve().parent
start=monotonic()
limit=float(sys.argv[1]) if len(sys.argv)>1 else 250
todo=[(r,0) for r in range(3,31,3)]+[(3*m+1,1) for m in range(2,9)]
def go(r,variant):
    J=[r+j+(r-1)*(j>=(r-1)//3)+(3*r+1)*(j>=2*((r-1)//3)+1)
       if variant else r+j+r*(j>=r//3)+3*r*(j>=2*r//3) for j in range(r)]
    D=r*(r-1)//2+sum(J); L=1<<D.bit_length(); H=D//2+1
    # n -> n log(n+1) is convex: the sorted diagonal maximizes
    # the product of entry coefficient sums among all permutations.
    B=factorial(r)*prod((i+j+1)**(i+j) for i,j in enumerate(J))
    primes=[];M=1
    for top,bot in ((2**25,1000),(2**26,2**25)):
        for h in range((top-2)//L,(bot-1)//L,-1):
            p=h*L+1
            if isprime(p):
                primes.append(p);M*=p
                if M>2*B:break
        if M>2*B:break
    assert M>2*B
    path=work/f"res-{r}-{variant}"
    size=path.stat().st_size if path.exists() else 0
    assert size%(4*H)==0
    done=size//(4*H); tic=monotonic()
    while done<len(primes):
        if monotonic()-start>limit:
            print("CHECKPOINT",r,variant,done,len(primes),flush=True)
            return False
        chunk=primes[done:done+12]
        cp=subprocess.run([str(work/"engine"),str(r),str(variant)],
                          input=('\n'.join(map(str,chunk))+'\n').encode(),
                          stdout=subprocess.PIPE,check=True)
        assert len(cp.stdout)==4*H*len(chunk)
        with path.open("ab") as out:out.write(cp.stdout)
        done+=len(chunk)
    with path.open("rb") as inp:
        def crt(a,b):
            if a+1==b:
                row=array("I");row.fromfile(inp,H)
                return primes[a],row
            mid=(a+b)//2
            m,x=crt(a,mid);n,y=crt(mid,b);inv=pow(m,-1,n)
            return m*n,[u+m*((v-u)*inv%n) for u,v in zip(x,y)]
        mod,c=crt(0,len(primes))
    assert mod==M
    c=[z if 2*z<M else z-M for z in c];assert max(map(abs,c))<=B
    edge=prod(factorial(j) for j in J)*prod(b-a for v,b in enumerate(J) for a in J[:v])
    assert c[0]==edge
    if r==3 and not variant:assert c[7]==1334455250267352673378380639744
    q=D//4;scan=[*range(2,q),*range(q+1,H),q,1,0]
    for k in scan:
        if c[k]<0:
            print("HIT",list(range(r)),J,D,k,c[k],flush=True);return False
    print(("variant" if variant else "original"),r,"D",D,
          "shoulder",q-2,"above-quarter",H-q-1,
          "strictly positive half",sum(z>0 for z in c),"/",H,
          "strict rise",all(x<y for x,y in zip(c,c[1:])),
          "floor(c2/c0)",c[2]//edge,"primes",len(primes),
          "seconds",round(monotonic()-tic,2),flush=True)
    if (r,variant) in ((3,0),(7,1)):
        print("sample J,k,c_k:",J,2,c[2],flush=True)
    return True
if __name__=="__main__":
    for r,v in todo:
        if not go(r,v):break
    else:print("ALL FAMILIES COMPLETE",flush=True)
'''
(work/"scan.py").write_text(driver)
subprocess.run([sys.executable,str(work/"scan.py"),"250"],check=True)
```
