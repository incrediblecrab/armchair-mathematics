```python
import os, shutil, subprocess, tempfile, time, math, hashlib
from pathlib import Path

cpp = r'''
#include <gmpxx.h>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using I=mpz_class;
using P=std::vector<I>;
void plus(P& a,const P& b,unsigned w=1,unsigned sh=0){
  if(a.size()<b.size())a.resize(b.size());
  I z;
  for(size_t i=0;i<b.size();++i){
    if(sh){mpz_mul_2exp(z.get_mpz_t(),b[i].get_mpz_t(),sh);
      mpz_addmul_ui(a[i].get_mpz_t(),z.get_mpz_t(),w);}
    else if(w==1)a[i]+=b[i];
    else mpz_addmul_ui(a[i].get_mpz_t(),b[i].get_mpz_t(),w);
  }
}
unsigned C(int n,int k){unsigned v=1;for(int i=1;i<=k;i++)v=v*(n-i+1)/i;return v;}
int main(int argc,char** argv){
  int K=atoi(argv[1]), N=K-2;
  FILE* disk[12][5]={};
  for(int u=1;u<=11;u++){
    std::array<std::vector<P>,5> F;
    for(int a=0;a<5;a++){
      if(u<11){disk[u][a]=tmpfile();if(!disk[u][a])return 2;}
      for(int v=1;v<u;v++)rewind(disk[v][a]);
      std::vector<P>D(N+1); F[a].resize(N+1);
      for(int n=0;n<=N;n++){
        int r=u+n+(a==0?0:a<3?1:2);
        P z(r+1);
        // D[i,n]=D[i+1,n]+2^(u+i)D[i,n-1], with diagonal T[n].
        // z accumulates the transform below its diagonal.
        for(int i=n-1;i>=0;i--){
          P& old=D[i]; old.resize(r+1);
          for(int l=0;l<r;l++){
            mpz_mul_2exp(old[l].get_mpz_t(),old[l].get_mpz_t(),u+i);
            z[l]+=old[l];old[l]=z[l];
          }
        }
        P t;
        if(a==1)plus(t,F[0][n]);
        if(a==2)plus(t,F[0][n],1,n+u);
        if(a==3){plus(t,F[0][n],1,2*(n+u));plus(t,F[1][n],2,2*(n+u));plus(t,F[2][n],3,n+u);}
        if(a==4)plus(t,F[1][n],1,2*(n+u));
        plus(z,t);
        P h=z;
        for(int v=1;v<u;v++){
          P in(r+1-(u-v));
          for(I& x:in)if(!mpz_inp_raw(x.get_mpz_t(),disk[v][a]))return 3;
          plus(h,in,C(u==11?12:u,v));
        }
        if(a==0||a==2)h[0]+=1;
        if(a==1)h[1]-=1;
        if(a>=3){h[1]+=1;h[2]+=1;}
        P& f=F[a][n];f.resize(r+1);
        I total=0;
        for(int l=0;l<=r/2;l++){
          total-=h[l];if(l)total+=h[r+1-l];
          f[l]=f[r-l]=total;
        }
        if(u==11 && n==N && a>=3){
          FILE* out=fopen(argv[a-1],"w");if(!out)return 4;
          for(int l=0;l<=r;l++){
            I b=h[r-l]+f[l];if(r%2)b=-b;
            mpz_out_str(out,16,b.get_mpz_t());fputc('\n',out);
          }
          fclose(out);
        }
        plus(t,f);
        for(int i=0;i<n;i++)plus(D[i],t);
        D[n]=std::move(t);
        if(u<11){
          plus(z,f);
          for(auto& x:z)if(!mpz_out_raw(disk[u][a],x.get_mpz_t()))return 5;
        }
      }
    }
    fprintf(stderr,"%d ",u);fflush(stderr);
  }
}
'''
def gamma(h):
    h=h.copy()
    d=len(h)-1
    g=[]
    for j in range(d//2+1):
        g.append(h[j])
        for i in range(d-2*j+1): h[i+j]-=g[-1]*math.comb(d-2*j,i)
    assert not any(h)
    return g

def isolates(g, bits=35):
    # Bernstein coefficients of (1-t)^d G(-t/(1-t)), scaled by d!.
    d=len(g)-1
    bern=[(-1)**i*v*math.factorial(i)*math.factorial(d-i) for i,v in enumerate(g)]
    power=[(-1)**i*sum(g[j]*math.comb(d-j,i-j) for j in range(i+1)) for i in range(d+1)]
    def val(k,b):
        s=power[-1]
        for j in range(1,d+1): s=s*k+(power[-1-j]<<(b*j))
        return s
    def rec(a,k,b):
        sg=[x>0 for x in a if x]
        changes=sum(x!=y for x,y in zip(sg,sg[1:]))
        if changes==0:return []
        if changes==1:
            assert a[0]*a[-1]<0
            sign=a[0]>0
            while b<bits:
                k*=2;b+=1
                m=val(k+1,b)
                if m==0:return [((k+1)<<(bits-b),(k+1)<<(bits-b))]
                k+=(m>0)==sign
            return [(k,k+1)]
        assert b<bits
        l=[];r=[]
        for i in range(d+1):
            l.append(a[0]<<(d-i));r.append(a[-1]<<(d-i))
            a=[v+w for v,w in zip(a,a[1:])]
        mid=[] if l[-1] else [((2*k+1)<<(bits-b-1),)*2]
        return rec(l,2*k,b+1)+mid+rec(r[::-1],2*k+1,b+1)
    return rec(bern,0,0)

print("compiler",shutil.which("g++"),"gmp header",Path("/usr/include/gmpxx.h").exists(),flush=True)
with tempfile.TemporaryDirectory(prefix="f6_") as name:
    p=Path(name)
    (p/"main.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"main.cpp"),"-lgmpxx","-lgmp","-o",str(p/"fast")],check=True)
    for k in (2,48,192):
        tic=time.monotonic()
        subprocess.run([p/"fast",str(k),p/"h",p/"d"],check=True)
        H,D=([int(i,16) for i in (p/f).read_text().split()] for f in ("h","d"))
        assert H.pop()==D.pop()==0 and H==H[::-1] and D==D[::-1]
        A,B=map(gamma,(H,D))
        assert min(A+B)>0
        if k==2:
            assert A==[184481792,524239672499,48702321051812,734981030862045,2551485024676649,1915058911216827,147518033999872]
            assert B==[46137344,171588937739,17650246555700,282613697453701,1018280319283961,778484068135011,59680413851648]
        print("\nk",k,"gamma degree",len(A)-1,"bits",max(A).bit_length(),"seconds",round(time.monotonic()-tic,2),flush=True)
        if k!=192:continue
        X,Y=map(isolates,(A,B))
        n=len(A)-1
        print("negative root counts",len(X),len(Y),"of",n,flush=True)
        if len(X)==len(Y)==n:
            gaps=[min(X[i+1][0],Y[i+1][0])-max(X[i][1],Y[i][1]) for i in range(n-1)]
            print("union separation units 2^-35:",min(gaps),"at",gaps.index(min(gaps)),
                  "failed gaps",[i for i,v in enumerate(gaps) if v<=0],flush=True)
            print("extreme root boxes (units 2^-35):",X[0],Y[0],X[-1],Y[-1],flush=True)
            if min(gaps)>0:
                sep=[0]+[(min(X[i+1][0],Y[i+1][0])+max(X[i][1],Y[i][1]))//2 for i in range(n-1)]+[2**35]
                print("common separator numerators",sep,flush=True)
        print("SHA256 of ascending gamma coefficients (lowercase hex, one per line including final newline):",
              [hashlib.sha256(''.join(f'{i:x}\n' for i in g).encode()).hexdigest() for g in (A,B)],flush=True)
```
