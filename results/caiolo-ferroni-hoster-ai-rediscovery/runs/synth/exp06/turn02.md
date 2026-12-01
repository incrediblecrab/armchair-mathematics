```python
from pathlib import Path
import shutil, subprocess, sys, time
p = Path("/tmp/f6_4sovpsoq")
print("compiler",shutil.which("g++"),"gmp header",Path("/usr/include/gmpxx.h").exists(),
      "disk MiB",shutil.disk_usage(p).free//2**20,flush=True)
cpp = r'''
#include <gmpxx.h>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using I=mpz_class;
using P=std::vector<I>;
using Row=std::array<P,5>;
void plus(P& a,const P& b,unsigned w=1,unsigned sh=0){
  if(a.size()<b.size())a.resize(b.size());
  I z;
  for(size_t i=0;i<b.size();++i){
    if(sh){mpz_mul_2exp(z.get_mpz_t(),b[i].get_mpz_t(),sh);
      mpz_addmul_ui(a[i].get_mpz_t(),z.get_mpz_t(),w);}
    else mpz_addmul_ui(a[i].get_mpz_t(),b[i].get_mpz_t(),w);
  }
}
unsigned C(int n,int k){unsigned v=1;for(int i=1;i<=k;i++)v=v*(n-i+1)/i;return v;}
int main(int argc,char** argv){
  int K=atoi(argv[1]), N=K-2;
  std::vector<std::vector<I>> Q(N+1);
  for(int n=0;n<=N;++n){
    Q[n].resize(n+1);Q[n][0]=Q[n][n]=1;
    for(int m=1;m<n;m++)Q[n][m]=Q[n-1][m-1]+(Q[n-1][m]<<m);
  }
  std::array<FILE*,12> disk{};
  for(int u=1;u<=11;u++){
    if(u<11){disk[u]=tmpfile();if(!disk[u])return 2;}
    for(int v=1;v<u;v++)rewind(disk[v]);
    std::vector<Row>T(N+1);
    for(int n=0;n<=N;n++){
      Row lower, cross, F;
      for(int v=1;v<u;v++) for(int a=0;a<5;a++){
        int r=v+n+(a==0?0:a<3?1:2);
        P in(r+1);
        for(I& z:in)if(!mpz_inp_raw(z.get_mpz_t(),disk[v]))return 3;
        plus(lower[a],in,C(u==11?12:u,v));
      }
      std::vector<I> w(n);
      for(int m=0;m<n;m++)w[m]=Q[n][m]<<(u*(n-m));
      for(int a=0;a<5;a++){
        int r=u+n+(a==0?0:a<3?1:2);
        P z(r+1);
        for(int m=0;m<n;m++){
          const P& t=T[m][a];
          for(size_t i=0;i<t.size();i++)
            mpz_addmul(z[i].get_mpz_t(),w[m].get_mpz_t(),t[i].get_mpz_t());
        }
        P& t=T[n][a];
        if(a==1)plus(t,F[0]);
        if(a==2)plus(t,F[0],1,n+u);
        if(a==3){plus(t,F[0],1,2*(n+u));plus(t,F[1],2,2*(n+u));plus(t,F[2],3,n+u);}
        if(a==4)plus(t,F[1],1,2*(n+u));
        plus(z,t);
        P h=z;
        plus(h,lower[a]);
        if(a==0||a==2)h[0]+=1;
        if(a==1)h[1]-=1;
        if(a>=3){h[1]+=1;h[2]+=1;}
        P& f=F[a];f.resize(r+1);
        I total=0;
        for(int i=0;i<=r/2;i++){
          total-=h[i];if(i)total+=h[r+1-i];
          f[i]=f[r-i]=total;
        }
        if(u==11 && n==N && a>=3){
          FILE* out=fopen(argv[a-1],"w");if(!out)return 4;
          for(int i=0;i<=r;i++){
            I b=h[r-i]+f[i];if(r%2)b=-b;
            mpz_out_str(out,16,b.get_mpz_t());fputc('\n',out);
          }
          fclose(out);
        }
        plus(t,f);
        if(u<11){
          plus(z,f);
          for(auto& x:z)if(!mpz_out_raw(disk[u],x.get_mpz_t()))return 5;
        }
      }
    }
    fprintf(stderr,"u=%d ",u);fflush(stderr);
  }
}
'''
(p/"fast.cpp").write_text(cpp)
build=subprocess.run(["g++","-O3","-std=c++17",str(p/"fast.cpp"),"-lgmpxx","-lgmp","-o",str(p/"fast")],capture_output=True,text=True)
print("build",build.returncode,build.stderr[:500],flush=True)
if not build.returncode:
    sys.path.insert(0,str(p));from reference import pencil
    for k in (8,32,64,96):
        before=time.monotonic()
        out=[p/f"{n}{k}.hex" for n in ("H","D")]
        proc=subprocess.run([p/"fast",str(k),*out],capture_output=True)
        assert not proc.returncode,(proc.returncode,proc.stderr)
        A,B=([int(i,16) for i in f.read_text().split()] for f in out)
        assert A[-1]==B[-1]==0 and A[:-1]==A[-2::-1] and B[:-1]==B[-2::-1]
        if k<=32:assert [A[:-1],B[:-1]]==pencil(k)
        print("k",k,"seconds",round(time.monotonic()-before,3),"bits",max(A).bit_length(),flush=True)
```
