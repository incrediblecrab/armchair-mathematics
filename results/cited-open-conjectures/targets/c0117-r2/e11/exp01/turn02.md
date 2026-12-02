```python
from pathlib import Path
import math, os, shutil, subprocess, time
from sympy import isprime

w = Path("lis3240_work")
w.mkdir(exist_ok=True)
for path in ("/sys/fs/cgroup/cpu.max", "/sys/fs/cgroup/memory.max"):
    p = Path(path)
    print(path, p.read_text().strip() if p.exists() else "unavailable")
print("disk free:", shutil.disk_usage(w).free, "affinity:", len(os.sched_getaffinity(0)))
N, K = 3241, 96
bound = math.factorial(N)
primes, prod = [], 1
for t in range(((1 << 30) - 2)//8192, 0, -1):
    p = 8192*t+1
    if isprime(p):
        primes.append(p)
        prod *= p
        if prod > bound:
            break
assert prod > bound and min(primes) > (1 << 29)
(w/"primes.txt").write_text("".join(f"{p}\n" for p in primes))
print("CRT primes:", len(primes), "bound bits:", bound.bit_length(), "modulus bits:", prod.bit_length())

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <vector>
using U=uint32_t; using V=uint64_t;
constexpr int L=8192, N=3241, K=96;
U p, pp, root[L], invroot[L], qr[L], qi[L], invlen[14], qlen[14];
using Poly=std::array<U,L>;
Poly a,b,c,f,prev,older,invf,xx,yy;
U mul(U x,U y){return V(x)*y%p;}
U power(U a,U b){U s=1;while(b){if(b&1)s=mul(s,a); a=mul(a,a);b>>=1;}return s;}
U quo(U x){return (V(x)<<32)/p;}
inline U sh(U a,U b,U q){return a*b-U((V(a)*q)>>32)*p;}
inline U norm(U a){return a>=p?a-p:a;}
inline U add(U a,U b){return norm(a+b);}
inline U sub(U a,U b){return a>=b?a-b:a+p-b;}
void setup(U prime){
 p=prime;pp=p+p; U z=0;
 for(U a=2;!z;++a){U b=power(a,(p-1)/L);if(power(b,L/2)==p-1)z=b;}
 U iz=power(z,p-2);
 for(int n=1,lev=0;n<=L;n*=2,++lev){
   invlen[lev]=power(n,p-2);qlen[lev]=quo(invlen[lev]);
   if(n==L)break;
   U step=power(z,L/(2*n)),istep=power(iz,L/(2*n)),v=1,iv=1;
   int t=0;
   for(int j=0;j<n;++j){
     root[n+t]=v;qr[n+t]=quo(v);invroot[n+t]=iv;qi[n+t]=quo(iv);
     v=mul(v,step);iv=mul(iv,istep);
     if(j+1<n){int bit=n>>1;while(t&bit){t^=bit;bit>>=1;}t^=bit;}
   }
 }
}
void fft(U *s,int n){
 for(int h=n/2,m=1;h;h>>=1,m*=2){
   for(int j=0;j<m;++j){U *x=s+2*j*h; U w=root[m+j],q=qr[m+j];
     for(int i=0;i<h;++i){U u=x[i];if(u>=pp)u-=pp;U v=sh(x[i+h],w,q);
       x[i]=u+v;x[i+h]=u+pp-v;
     }
   }
 }
 for(int i=0;i<n;++i){U u=s[i];if(u>=pp)u-=pp;s[i]=norm(u);}
}
void ifft(U *s,int n){
 int lev=0;
 for(int h=1,m=n/2;m;h*=2,m>>=1,++lev){
   for(int j=0;j<m;++j){U *x=s+2*j*h;U w=invroot[m+j],q=qi[m+j];
     for(int i=0;i<h;++i){U u=x[i],v=x[i+h],sum=u+v;
       x[i]=sum>=pp?sum-pp:sum;x[i+h]=sh(u+pp-v,w,q);
     }
   }
 }
 U w=invlen[lev],q=qlen[lev];for(int i=0;i<n;++i)s[i]=norm(sh(s[i],w,q));
}
void reciprocal(const Poly& f,Poly& g){
 g.fill(0);g[0]=1;
 for(int h=1;h<4096;h*=2){int n=2*h;
   std::copy_n(f.data(),n,xx.data());std::copy_n(g.data(),h,yy.data());
   std::fill(yy.begin()+h,yy.begin()+n,0);
   fft(xx.data(),n);fft(yy.data(),n);
   for(int i=0;i<n;++i)xx[i]=mul(xx[i],yy[i]);ifft(xx.data(),n);
   std::copy_n(xx.data()+h,h,xx.data());std::fill(xx.begin()+h,xx.begin()+n,0);
   fft(xx.data(),n);for(int i=0;i<n;++i)xx[i]=mul(xx[i],yy[i]);ifft(xx.data(),n);
   for(int i=0;i<h;++i)g[i+h]=xx[i]?p-xx[i]:0;
 }
}
void compute(U prime, const std::string& path){
 setup(prime);
 std::array<U,N+K+1> fac{},ifac{};
 fac[0]=1;for(int s=1;s<=N+K;++s)fac[s]=mul(fac[s-1],s);
 ifac[N+K]=power(fac[N+K],p-2);
 for(int s=N+K;s;--s)ifac[s-1]=mul(ifac[s],s);
 int deg=N+K-1;older.fill(0);older[0]=1;prev.fill(0);
 for(int s=0;s<=deg;++s)prev[s]=mul(ifac[s],ifac[s]);
 std::string tmp=path+".part";FILE *fp=fopen(tmp.c_str(),"wb");if(!fp)std::abort();
 std::array<U,N+1> row;std::array<U,N+1> sums{};
 std::array<U,N+1> cat{};cat[0]=1;
 for(int s=1;s<=N;++s)cat[s]=mul(mul(cat[s-1],4*s-2),power(s+1,p-2));
 for(int k=1;k<=K;++k){
   for(int s=0;s<=N;++s){
     row[s]=mul(sub(prev[s],older[s]),mul(fac[s],fac[s]));
     sums[s]=add(sums[s],row[s]);
     if(s>0 && k==1)assert(row[s]==1);
     if(s>0 && k==2)assert(sums[s]==cat[s]);
     if(s==k)assert(row[s]==1 && sums[s]==fac[s]);
     if(s<k)assert(row[s]==0);
   }
   if(k==3)assert(row[8]==14337 && row[11]==3704504);
   if(fwrite(row.data(),sizeof(U),N+1,fp)!=N+1)std::abort();
   if(k==K)break;
   a=prev;b.fill(0);c.fill(0);
   for(int s=1;s<=deg;++s){b[s]=mul(a[s],s);c[s]=mul(b[s],s);}
   fft(a.data(),L);fft(b.data(),L);fft(c.data(),L);
   for(int i=0;i<L;++i)a[i]=sub(mul(a[i],c[i]),mul(b[i],b[i]));
   ifft(a.data(),L);std::copy_n(a.data()+1,deg,a.data());
   std::fill(a.begin()+deg,a.end(),0);
   if(k>1){
     reciprocal(older,invf);fft(a.data(),L);fft(invf.data(),L);
     for(int i=0;i<L;++i)a[i]=mul(a[i],invf[i]);ifft(a.data(),L);
   }
   --deg;older=prev;prev.fill(0);std::copy_n(a.data(),deg+1,prev.data());
   assert(prev[0]==1);
 }
 if(fclose(fp)!=0 || std::rename(tmp.c_str(),path.c_str())!=0)std::abort();
}
int main(int argc,char **argv){
 if(argc!=4)return 2;
 std::ifstream in(std::string(argv[1])+"/primes.txt");
 std::vector<U> primes;U z;while(in>>z)primes.push_back(z);
 for(int i=std::atoi(argv[2]);i<std::atoi(argv[3]);++i){
   std::string path=std::string(argv[1])+"/r"+std::to_string(i)+".bin";
   std::ifstream have(path,std::ios::binary|std::ios::ate);
   if(have && have.tellg()==std::streamoff((N+1)*K*4))continue;
   compute(primes.at(i),path);
 }
}
'''
(w/"rows.cpp").write_text(src)
subprocess.run(["g++","-O3","-march=native","-std=c++17",str(w/"rows.cpp"),"-o",str(w/"rows")], check=True)
t=time.monotonic()
subprocess.run([str(w/"rows"),str(w),"0","3"], check=True)
print("first three prime grids, seconds:", round(time.monotonic()-t,3),
      "bytes per grid:", (w/"r0.bin").stat().st_size)
```
