```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path
from collections import defaultdict

# Expand Gessel's determinant in y=1/x, z=I_1(2x)/I_0(2x),
# with the common factor I_0(2x)^k removed.
def add(a, b, sign=1):
    c = a.copy()
    for ij, v in b.items():
        c[ij] = c.get(ij, 0) + sign*v
    return {ij:v for ij,v in c.items() if v}

def mul(a, b):
    c = defaultdict(int)
    for (d,j), u in a.items():
        for (e,i), v in b.items():
            c[d+e,j+i] += u*v
    return {ij:v for ij,v in c.items() if v}

def det(a):
    N = len(a)
    dp = {0:{(0,0):1}}
    for i in range(N):
        nd = {}
        for mask, p in dp.items():
            for j in range(N):
                if not (mask >> j & 1):
                    nm = mask | 1 << j
                    sign = (-1)**((mask >> (j+1)).bit_count())
                    nd[nm] = add(nd.get(nm, {}), mul(p, a[i][j]), sign)
        dp = nd
    return dp[(1<<N)-1]

def expansion(k):
    I = [{(0,0):1}, {(0,1):1}]
    for j in range(1,k-1):
        I.append(add(I[-2], {(d+1,i):-j*v for (d,i),v in I[-1].items()}))
    l = k//2
    M = [[I[abs(i-j)] for j in range(k)] for i in range(k)]
    A = [[add(M[i][j], M[i][k-1-j], -1) for j in range(l)] for i in range(l)]
    S = [[add(M[i][j], M[i][k-1-j]) for j in range(l)] for i in range(l)]
    if k%2:
        for i in range(l):
            S[i].append(M[i][l])
        S.append([add(M[l][j], M[l][j]) for j in range(l)] + [M[l][l]])
    p = mul(det(A),det(S))
    assert all((d-j)%2 == 0 and 0 <= j <= k for d,j in p)
    return p

tmp = Path(tempfile.mkdtemp(prefix="lis_exact_"))
print("workspace", tmp, flush=True)
for k in [6,7,8,9,12,13,14,15]:
    p = expansion(k)
    (tmp/f"op{k}").write_text(f"{k} {len(p)}\n" + "".join(
        f"{d} {j} {v}\n" for (d,j),v in sorted(p.items())))
    print("operator", k, len(p), max(d for d,j in p), flush=True)

src = r'''
#include <gmpxx.h>
#include <vector>
#include <fstream>
#include <iostream>
#include <string>
#include <algorithm>
#include <stdexcept>
using namespace std;
using Z=mpz_class;
struct Term {int s,b,j; Z v;};
struct Op {
  int k,S=0,T=0,low=0,t=0,R;
  vector<Term> p; vector<vector<Z>> ring;
  vector<Z> wa,wb; Z work,w,sum,den;
  Op(int K):k(K) {
    ifstream f("op"+to_string(k)); int kk,N;
    if(!(f>>kk>>N) || kk!=k) throw runtime_error("bad operator");
    for(int i=0;i<N;i++){int d,j; Z v; f>>d>>j>>v;
      int s=(d-j)/2,b=(d+j)/2; S=max(S,s); T=max(T,b);low=min(low,s);
      p.push_back({s,b,j,v});}
    R=max(2,S-low+1); ring.resize(R,vector<Z>(k+1));
    wa.resize(S-low+1); wb.resize(T+1);
    ring[0][0]=1; for(int j=1;j<=k;j++)ring[0][j]=ring[0][j-1]*j;
  }
  void advance(int target){
    // N(t,j)=t!(t+j)![x^(2t+j)] I_0^(k-j) I_1^j.
    while(t<target){
      auto &a=ring[t%R]; ++t; auto &b=ring[t%R];
      b[0]=k*a[1];
      for(int j=1;j<k;j++){
        mpz_mul_ui(work.get_mpz_t(),a[j+1].get_mpz_t(),(unsigned long)t*(k-j));
        mpz_divexact_ui(b[j].get_mpz_t(),work.get_mpz_t(),t+j);
        mpz_addmul_ui(b[j].get_mpz_t(),b[j-1].get_mpz_t(),j);
      }
      b[k]=k*b[k-1];
    }
  }
  Z value(int n){
    advance(n+S);
    wa[S-low]=1; wb[T]=1;
    for(int i=S;i>low;i--)wa[i-1-low]=wa[i-low]*(n+i);
    for(int i=T;i>0;i--)wb[i-1]=wb[i]*(n+i);
    sum=0;
    for(auto &e:p)if(n+e.s>=0){
      w=wa[e.s-low]*wb[e.b]*e.v;
      mpz_addmul(sum.get_mpz_t(),w.get_mpz_t(),ring[(n+e.s)%R][e.j].get_mpz_t());
    }
    den=wa[-low]*wb[0]; Z result;
    mpz_divexact(result.get_mpz_t(),sum.get_mpz_t(),den.get_mpz_t());
    return result;
  }
};
long bits(const Z&v){return mpz_sizeinbase(v.get_mpz_t(),2);}
int main(int argc,char**argv){
  int k0=stoi(argv[1]), k1=stoi(argv[2]),lo=stoi(argv[3]),hi=stoi(argv[4]);
  vector<Op> ops;for(int k=k0;k<=k1;k++)ops.emplace_back(k);
  Z ma=0,mb=1; int arg=0,fail=0; long recordLower=-1000000000;
  for(int n=lo;n<=hi;n++){
    vector<Z> v; for(auto &o:ops)v.push_back(o.value(n));
    if(k0==k1){
      string name="u"+to_string(k0)+"_"+to_string(n);
      FILE*f=fopen(name.c_str(),"wb");if(!f)return 3;
      mpz_out_raw(f,v[0].get_mpz_t());fclose(f);
      cout<<"exact cumulative "<<k0<<" "<<n<<" bits "<<bits(v[0])<<endl;
      continue;
    }
    if(v.size()!=4)return 4;
    Z a=v[1]-v[0], b=v[2]-v[1], c=v[3]-v[2];
    if(n==10 && k0==6 && (a!=38281||b!=2521||c!=81))return 5;
    if(a<=0||b<=0||c<=0)return 6;
    long upper=bits(a)+bits(c)-2*bits(b)+2;
    if(upper<=recordLower && upper<=-2)continue;
    Z x=a*c,y=b*b;
    if(8*x>3*y)++fail;
    if(x*mb>y*ma){ma=x;mb=y;arg=n;recordLower=bits(x)-bits(y)-1;}
  }
  if(arg){Z scale; mpz_ui_pow_ui(scale.get_mpz_t(),10,60);
    Z fl=scale*ma/mb;
    cout<<"range "<<lo<<" "<<hi<<" examined "<<hi-lo+1<<" threshold_exceedances "<<fail
        <<" argmax "<<arg<<" floor(10^60 max q) "<<fl<<endl;}
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
exe = str(tmp/"counts")
p = subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe,"-lgmpxx","-lgmp"],
                   input=src, text=True, capture_output=True)
if p.returncode:
    print(p.stderr[:3000])
else:
    for lo,hi in [(10,10),(1281,30455)]:
        start=time.monotonic()
        p=subprocess.run([exe,"6","9",str(lo),str(hi)],cwd=tmp,
                         text=True,capture_output=True,timeout=245)
        print("return",p.returncode,p.stdout,p.stderr,"seconds",round(time.monotonic()-start,2),flush=True)
        assert p.returncode==0
```
