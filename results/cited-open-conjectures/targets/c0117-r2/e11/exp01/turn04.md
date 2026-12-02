```python
from pathlib import Path
from tempfile import TemporaryDirectory
from math import factorial
from sympy import isprime
import os, shutil, subprocess, time

N, K = 3241, 96
bound = factorial(N)
primes, modulus = [], 1
for t in range(((1 << 30) - 2) // 8192, 0, -1):
    p = 8192*t + 1
    if isprime(p):
        primes.append(p)
        modulus *= p
        if modulus > bound:
            break
assert modulus > bound and min(primes) > (1 << 29)
assert shutil.disk_usage(".").free > 4*len(primes)*K*(N+1) + 100_000_000

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <utility>
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>
#include <omp.h>
#include <gmpxx.h>
using U=uint32_t; using V=uint64_t; using Z=mpz_class;
constexpr int L=8192,N=3241,K=96,BLOCK=64;
constexpr size_t GRID=size_t(N+1)*K;
using Poly=std::array<U,L>;
thread_local U p,pp,root[L],iroot[L],qr[L],qi[L],il[14],ql[14];
thread_local Poly a,b,c,prevf,older,invf,xx,yy;

U pw(U x,U e,U m){
 U y=1;while(e){if(e&1)y=V(y)*x%m;x=V(x)*x%m;e>>=1;}return y;
}
inline U mul(U x,U y){return V(x)*y%p;}
inline U quo(U x){return (V(x)<<32)/p;}
inline U sh(U x,U y,U q){return x*y-U((V(x)*q)>>32)*p;}
inline U norm(U x){return x>=p?x-p:x;}
inline U sub(U x,U y){return x>=y?x-y:x+p-y;}

void setup(U prime){
 p=prime;pp=2*p;U z=0;
 for(U x=2;!z;++x){U y=pw(x,(p-1)/L,p);if(pw(y,L/2,p)==p-1)z=y;}
 U iz=pw(z,p-2,p);
 for(int n=1,lev=0;n<=L;n*=2,++lev){
  il[lev]=pw(n,p-2,p);ql[lev]=quo(il[lev]);if(n==L)break;
  U step=pw(z,L/(2*n),p),is=pw(iz,L/(2*n),p),v=1,iv=1;
  for(int j=0,t=0;j<n;++j){
   root[n+t]=v;qr[n+t]=quo(v);iroot[n+t]=iv;qi[n+t]=quo(iv);
   v=mul(v,step);iv=mul(iv,is);
   if(j+1<n){int bit=n>>1;while(t&bit){t^=bit;bit>>=1;}t^=bit;}
  }
 }
}
void fft(U *s,int n){
 for(int h=n/2,m=1;h;h>>=1,m*=2)
  for(int j=0;j<m;++j){U *x=s+2*j*h,w=root[m+j],q=qr[m+j];
   for(int i=0;i<h;++i){U u=x[i];if(u>=pp)u-=pp;U v=sh(x[i+h],w,q);
    x[i]=u+v;x[i+h]=u+pp-v;
   }
  }
 for(int i=0;i<n;++i){U u=s[i];if(u>=pp)u-=pp;s[i]=norm(u);}
}
void ifft(U *s,int n){
 int lev=0;
 for(int h=1,m=n/2;m;h*=2,m>>=1,++lev)
  for(int j=0;j<m;++j){U *x=s+2*j*h,w=iroot[m+j],q=qi[m+j];
   for(int i=0;i<h;++i){U u=x[i],v=x[i+h],sum=u+v;
    x[i]=sum>=pp?sum-pp:sum;x[i+h]=sh(u+pp-v,w,q);
   }
  }
 for(int i=0;i<n;++i)s[i]=norm(sh(s[i],il[lev],ql[lev]));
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
void rows(U prime,U *out){
 setup(prime);
 std::array<U,N+K+1> fac{},ifac{};
 fac[0]=1;for(int s=1;s<=N+K;++s)fac[s]=mul(fac[s-1],s);
 ifac[N+K]=pw(fac[N+K],p-2,p);
 for(int s=N+K;s;--s)ifac[s-1]=mul(ifac[s],s);
 int deg=N+K-1;older.fill(0);older[0]=1;prevf.fill(0);
 for(int s=0;s<=deg;++s)prevf[s]=mul(ifac[s],ifac[s]);
 for(int k=1;k<=K;++k){
  for(int s=0;s<=N;++s)out[s]=mul(sub(prevf[s],older[s]),mul(fac[s],fac[s]));
  assert(out[k]==1);if(k==3)assert(out[8]==14337 && out[11]==3704504);
  out+=N+1;if(k==K)break;
  a=prevf;b.fill(0);c.fill(0);
  for(int s=1;s<=deg;++s){b[s]=mul(a[s],s);c[s]=mul(b[s],s);}
  fft(a.data(),L);fft(b.data(),L);fft(c.data(),L);
  for(int i=0;i<L;++i)a[i]=sub(mul(a[i],c[i]),mul(b[i],b[i]));
  ifft(a.data(),L);std::copy_n(a.data()+1,deg,a.data());
  std::fill(a.begin()+deg,a.end(),0);
  if(k>1){
   reciprocal(older,invf);fft(a.data(),L);fft(invf.data(),L);
   for(int i=0;i<L;++i)a[i]=mul(a[i],invf[i]);ifft(a.data(),L);
  }
  --deg;older=prevf;prevf.fill(0);std::copy_n(a.data(),deg+1,prevf.data());
  assert(prevf[0]==1);
 }
}

// A different prime prefix suffices for each size block, since p(s,k)<=s!.
struct CRT{
 int n=0;Z M=1;std::vector<U> prime,weight,qw;
 std::vector<std::vector<Z>> tree;
 CRT(const std::vector<U>& primes,const Z& bound){
  while(M<=bound){U v=primes.at(n++);prime.push_back(v);M*=v;}
  for(U v:prime){
   Z t;mpz_divexact_ui(t.get_mpz_t(),M.get_mpz_t(),v);
   U w=pw(mpz_fdiv_ui(t.get_mpz_t(),v),v-2,v);
   weight.push_back(w);qw.push_back((V(w)<<32)/v);
  }
  std::vector<Z> leaf;
  for(int j=0;j<n;j+=2){
   Z z=prime[j];if(j+1<n)z*=prime[j+1];leaf.push_back(std::move(z));
  }
  tree.push_back(std::move(leaf));
  while(tree.back().size()>1){
   const auto& v=tree.back();std::vector<Z> next;
   for(size_t j=0;j<v.size();j+=2){
    Z z=v[j];if(j+1<v.size())z*=v[j+1];next.push_back(std::move(z));
   }
   tree.push_back(std::move(next));
  }
  assert(tree.back()[0]==M);
 }
 void recover(const U* r,std::vector<Z>& x,Z& result)const{
  auto scaled=[&](int j)->U{
   U v=r[j]*weight[j]-U((V(r[j])*qw[j])>>32)*prime[j];
   return v>=prime[j]?v-prime[j]:v;
  };
  for(int j=0;j<n;j+=2){
   unsigned long z=scaled(j);
   if(j+1<n)z=z*prime[j+1]+(unsigned long)scaled(j+1)*prime[j];
   mpz_set_ui(x[j/2].get_mpz_t(),z);
  }
  for(size_t h=0;h+1<tree.size();++h){
   const auto& v=tree[h];
   for(size_t j=0;j<v.size();j+=2){
    auto out=x[j/2].get_mpz_t();
    if(j+1==v.size()){mpz_set(out,x[j].get_mpz_t());continue;}
    mpz_mul(out,x[j].get_mpz_t(),v[j+1].get_mpz_t());
    mpz_addmul(out,x[j+1].get_mpz_t(),v[j].get_mpz_t());
   }
  }
  mpz_mod(result.get_mpz_t(),x[0].get_mpz_t(),M.get_mpz_t());
 }
};
struct Tally{
 long all[3][3]{},overlap[3][3]{};
 std::vector<std::array<int,3>> bad;
};
Z bin(int n,int k){Z z;mpz_bin_uiui(z.get_mpz_t(),n,k);return z;}
Z stable(int s,int k,const std::vector<Z>& fac){
 int a=s-k;assert(s>=2*a);Z sum=0;
 for(int j=0;j<=a;++j){Z v=bin(s,j);v=v*v*fac[j]*bin(2*s-2*j-1,a-j);
  if((a-j)&1)sum-=v;else sum+=v;
 }
 return sum;
}
void totals(const std::vector<Tally>& ts,bool overlap){
 for(int t=0;t<3;++t){
  long h[3]{};for(const auto& v:ts)for(int j=0;j<3;++j)
   h[j]+=overlap?v.overlap[t][j]:v.all[t][j];
  printf(" %s=(%ld,%ld,%ld)",t==0?"size":t==1?"width":"odds",h[0],h[1],h[2]);
 }
 puts("");fflush(stdout);
}
int main(int argc,char** argv){
 static_assert(sizeof(unsigned long)>=8);
 assert(argc==2);std::vector<U> primes;U z;while(std::cin>>z)primes.push_back(z);
 size_t bytes=sizeof(U)*GRID*primes.size();
 int fd=open(argv[1],O_CREAT|O_EXCL|O_RDWR,0600);assert(fd>=0);
 assert(ftruncate(fd,bytes)==0);
 U* data=(U*)mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);
 assert(data!=MAP_FAILED);
 double t0=omp_get_wtime();
 #pragma omp parallel for schedule(dynamic,1)
 for(int j=0;j<(int)primes.size();++j)rows(primes[j],data+size_t(j)*GRID);
 printf("All %zu prime grids computed in %.2fs\n",primes.size(),omp_get_wtime()-t0);
 fflush(stdout);
 std::vector<Z> fac(N+1),cat(N+1),sums(K+1);
 fac[0]=cat[0]=1;
 for(int s=1;s<=N;++s){
  fac[s]=fac[s-1]*s;cat[s]=cat[s-1]*(4*s-2);
  mpz_divexact_ui(cat[s].get_mpz_t(),cat[s].get_mpz_t(),s+1);
 }
 std::vector<CRT> groups;
 for(int lo=0;lo<=N;lo+=BLOCK)groups.emplace_back(primes,fac[std::min(N,lo+BLOCK-1)]);
 std::vector<Z> cur(N+1),last(N+1),hc(N),hp(N);const Z one=1;
 std::vector<Tally> ts(omp_get_max_threads());
 for(int k=1;k<=K;++k){
  #pragma omp parallel
  {
   std::vector<Z> work((primes.size()+1)/2);
   std::vector<U> buf(BLOCK*primes.size());
   #pragma omp for schedule(dynamic,1)
   for(int g=0;g<(int)groups.size();++g){
    int lo=g*BLOCK,len=std::min(BLOCK,N+1-lo);const CRT& q=groups[g];
    for(int j=0;j<q.n;++j){
     const U *rr=data+size_t(j)*GRID+(k-1)*(N+1)+lo;
     for(int i=0;i<len;++i)buf[i*q.n+j]=rr[i];
    }
    for(int i=0;i<len;++i)q.recover(buf.data()+i*q.n,work,cur[lo+i]);
   }
  }
  for(int s=0;s<=N;++s){
   assert(cur[s]<=fac[s] && (cur[s]>0)==(s>=k));
   if(k==1 && s>0)assert(cur[s]==1);
   if(k==2 && s>0)assert(cur[s]==cat[s]-1);
   if(s==k+1)assert(cur[s]==k*k);
   if(s<=K)sums[s]+=cur[s];
   if(s>0 && s<N){
    if(k<=s)hc[s]=cur[s+1]-last[s];else hc[s]=2*s-1;
    if(s==k)assert(hc[s]==2*s-1);
   }
  }
  for(auto [s,w]:{std::pair<int,int>{96,95},{123,80},{159,81},{190,96}})
   if(k==w)assert(cur[s]==stable(s,k,fac));
  #pragma omp parallel
  {
   Tally& t=ts[omp_get_thread_num()];Z l,r;
   auto test=[&](int ty,int s,int w,const Z& a,const Z& b,const Z& c,const Z& d){
    mpz_mul(l.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());
    mpz_mul(r.get_mpz_t(),c.get_mpz_t(),d.get_mpz_t());
    int v=mpz_cmp(l.get_mpz_t(),r.get_mpz_t()),sign=(v>0)-(v<0);
    ++t.all[ty][1+sign];
    if(s>=128 && s<=1633-(ty!=1) && w<=68-(ty!=0))++t.overlap[ty][1+sign];
    if(sign<0 && t.bad.size()<12)t.bad.push_back({ty,s,w});
   };
   #pragma omp for schedule(dynamic,64)
   for(int s=1;s<N;++s){
    const Z& den=k<=s?cur[s]:one;
    if(s+1<N)test(0,s,k,hc[s+1],den,hc[s],k<=s+1?cur[s+1]:one);
    if(k>1){
     test(1,s,k-1,hc[s],k-1<=s?last[s]:one,hp[s],den);
     if(s+1<N)test(2,s,k-1,last[s],cur[s+1],cur[s],last[s+1]);
    }
   }
  }
  if(k%16==0){
   printf("Through width %d, %.2fs; triples (reversed,equal,strict):",k,omp_get_wtime()-t0);
   totals(ts,false);
  }
  if(k==K)printf("p(%d,%d): %zu bits, residue mod 1000000007 = %lu\n",
   N,K,mpz_sizeinbase(cur[N].get_mpz_t(),2),mpz_fdiv_ui(cur[N].get_mpz_t(),1000000007));
  cur.swap(last);hc.swap(hp);
 }
 for(int s=1;s<=K;++s)assert(sums[s]==fac[s]);
 printf("Overlap with prior rectangle:");totals(ts,true);
 for(const auto& t:ts)for(auto x:t.bad)
  printf("REVERSAL type=%d base_s=%d base_k=%d\n",x[0],x[1],x[2]);
 printf("Catalan column, factorial totals through 96, diagonal boundary, and stable cells passed.\n");
 assert(munmap(data,bytes)==0);close(fd);
}
'''
with TemporaryDirectory(prefix="lis_order_", dir=".") as name:
    w = Path(name).resolve()
    (w/"screen.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "-fopenmp",
                    str(w/"screen.cpp"), "-lgmpxx", "-lgmp", "-o", str(w/"screen")], check=True)
    env = dict(os.environ, OMP_NUM_THREADS=str(min(4, len(os.sched_getaffinity(0)))),
               OMP_DYNAMIC="FALSE")
    print("CRT primes:", len(primes), "modulus bits:", modulus.bit_length(),
          "3241! bits:", bound.bit_length(), flush=True)
    subprocess.run([str(w/"screen"), str(w/"residues.bin")],
                   input=" ".join(map(str, primes)), text=True, env=env, check=True)
```
