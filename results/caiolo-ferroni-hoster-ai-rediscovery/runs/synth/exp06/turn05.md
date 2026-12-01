```python
import hashlib, math, subprocess, tempfile
from fractions import Fraction
from pathlib import Path

cpp = r'''
#include <gmpxx.h>
#include <array>
#include <vector>
#include <cstdio>
using Z=mpz_class;
using V=std::vector<Z>;
void add(V& a,const V& b,unsigned w=1,unsigned shift=0){
  if(a.size()<b.size())a.resize(b.size());
  Z t;
  for(unsigned i=0;i<b.size();i++){
    if(shift){mpz_mul_2exp(t.get_mpz_t(),b[i].get_mpz_t(),shift);
      mpz_addmul_ui(a[i].get_mpz_t(),t.get_mpz_t(),w);}
    else if(w==1)a[i]+=b[i];
    else mpz_addmul_ui(a[i].get_mpz_t(),b[i].get_mpz_t(),w);
  }
}
unsigned C(int n,int k){unsigned v=1;for(int i=1;i<=k;i++)v=v*(n-i+1)/i;return v;}
int main(int argc,char** argv){
  FILE* disk[12][5]={};
  for(int u=1;u<=11;u++){
    std::array<std::vector<V>,5> F;
    for(int a=0;a<5;a++){
      if(u<11 && !(disk[u][a]=tmpfile()))return 2;
      for(int v=1;v<u;v++)rewind(disk[v][a]);
      std::vector<V>D(191); F[a].resize(191);
      for(int n=0;n<=190;n++){
        int r=u+n+(a==0?0:a<3?1:2);
        V z(r+1);
        for(int i=n-1;i>=0;i--){
          V& old=D[i]; old.resize(r+1);
          for(int l=0;l<r;l++){
            mpz_mul_2exp(old[l].get_mpz_t(),old[l].get_mpz_t(),u+i);
            z[l]+=old[l];old[l]=z[l];
          }
        }
        V t;
        if(a==1)add(t,F[0][n]);
        if(a==2)add(t,F[0][n],1,n+u);
        if(a==3){add(t,F[0][n],1,2*(n+u));add(t,F[1][n],2,2*(n+u));add(t,F[2][n],3,n+u);}
        if(a==4)add(t,F[1][n],1,2*(n+u));
        add(z,t);
        V h=z;
        for(int v=1;v<u;v++){
          V in(r+1-(u-v));
          for(Z& x:in)if(!mpz_inp_raw(x.get_mpz_t(),disk[v][a]))return 3;
          add(h,in,C(u==11?12:u,v));
        }
        if(a==0||a==2)h[0]+=1;
        if(a==1)h[1]-=1;
        if(a>=3){h[1]+=1;h[2]+=1;}
        V& f=F[a][n];f.resize(r+1);
        Z total=0;
        for(int l=0;l<=r/2;l++){
          total-=h[l];if(l)total+=h[r+1-l];
          f[l]=f[r-l]=total;
        }
        if(u==11 && n==190 && a>=3){
          FILE* out=fopen(argv[a-2],"w");if(!out)return 4;
          for(int l=0;l<=r;l++){
            Z b=-(h[r-l]+f[l]);
            mpz_out_str(out,16,b.get_mpz_t());fputc('\n',out);
          }
          fclose(out);
        }
        add(t,f);
        for(int i=0;i<n;i++)add(D[i],t);
        D[n]=std::move(t);
        if(u<11){add(z,f);for(auto& x:z)if(!mpz_out_raw(disk[u][a],x.get_mpz_t()))return 5;}
      }
    }
  }
}
'''
def gamma(path):
    h=[int(z,16) for z in path.read_text().split()]
    assert h.pop()==0 and len(h)==203 and h==h[::-1]
    g=[]
    for i in range(102):
        g.append(h[i])
        for j in range(203-2*i): h[i+j]-=g[-1]*math.comb(202-2*i,j)
    assert not any(h) and min(g)>0
    return g

with tempfile.TemporaryDirectory(prefix="f6_") as name:
    p=Path(name)
    (p/"compute.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",p/"compute.cpp","-lgmpxx","-lgmp","-o",p/"compute"],check=True)
    subprocess.run([p/"compute",p/"h",p/"d"],check=True)
    A,B=[gamma(p/f) for f in ("h","d")]
d=101
assert [v%1000003 for v in (A[0],B[0],A[-1],B[-1])]==[628407,129217,824145,560509]
hashes=[hashlib.sha256(''.join(f'{v:x}\n' for v in g).encode()).hexdigest() for g in (A,B)]
assert hashes==['e3800d76b3ff136d5db81d07804b136444f4e09a98369fe0f36fafd53a37e641','c02404354c04dd81c3d111c5c7bff97206566ac8caa30ac87487ba8d6cd1ad28']

def transformed(g):
    return [(-1)**i*sum(g[j]*math.comb(d-j,i-j) for j in range(i+1)) for i in range(d+1)]
def evaluator(co,bits):
    desc=[v<<(bits*(d-i)) for i,v in enumerate(co)][::-1]
    def ev(k):
        a=desc[0]
        for z in desc[1:]: a=a*k+z
        return (a>0)-(a<0)
    return ev

co=list(map(transformed,(A,B)))
ev1,ev2=[evaluator(g,12) for g in co]
signs=[(ev1(i),ev2(i)) for i in range(4097)]
for bits in range(8,13):
    step=1<<(12-bits)
    sep=[0]
    for i in range(step,4097,step):
        need=(-1)**len(sep)
        if signs[i]==(need,need): sep.append(i//step)
    if len(sep)==102: break
assert len(sep)==102
sep[-1]=1<<bits
assert all(signs[i*step]==((-1)**j,)*2 for j,i in enumerate(sep))
print("certified common alternating signs; dyadic denominator",1<<bits,"numerators",sep,flush=True)

D=1<<38
def boxes(g):
    sign=evaluator(g,38)
    res=[]
    for j,(a,b) in enumerate(zip(sep,sep[1:])):
        a<<=38-bits; b<<=38-bits
        while b-a>1:
            m=(a+b)//2
            s=sign(m)
            if s==0: a=b=m; break
            if s==(-1)**j:a=m
            else:b=m
        res.append((Fraction(a,D-a),Fraction(b,D-b)))
    return res
X,Y=map(boxes,co)
for name,Z in (("s=2",X),("s=infinity (slope)",Y)):
    lo=min(Z[i+1][0]/Z[i][1] for i in range(100))
    hi=min(Z[i+1][1]/Z[i][0] for i in range(100))
    print(name,"minimum consecutive gamma-root magnitude ratio, bounds times 10^6:",
          math.floor(lo*10**6),math.ceil(hi*10**6))
lo=min(min(X[i+1][0],Y[i+1][0])/max(X[i][1],Y[i][1]) for i in range(100))
print("uniform lower bound, multiplied by 10^6 and rounded down:",math.floor(lo*10**6))
```
