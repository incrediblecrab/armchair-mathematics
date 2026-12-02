```python
from pathlib import Path
import os, shutil, subprocess, time
from math import factorial, prod

wd = Path("/tmp/lis_exact_2wgblc8e")
assert wd.is_dir() and all((wd/f"op{k}").is_file() for k in range(12,16))
src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Z=mpz_class;
using Clock=chrono::steady_clock;
struct Term {int s,b,j; Z v;};
void store(FILE*f,const Z&z){if(!mpz_out_raw(f,z.get_mpz_t()))throw runtime_error("write");}
void load(FILE*f,Z&z){if(!mpz_inp_raw(z.get_mpz_t(),f))throw runtime_error("read");}
int main(int argc,char**argv){
  int n=stoi(argv[1]);
  auto deadline=Clock::now()+chrono::seconds(stoi(argv[2]));
  for(int k=12;k<=15;k++){
    string stem="moving_"+to_string(n)+"_"+to_string(k), cp=stem+".checkpoint", out=stem+".count";
    if(ifstream(out).good())continue;
    int kk,nt; ifstream f("op"+to_string(k)); if(!(f>>kk>>nt)||kk!=k)return 2;
    vector<Term> p; int low=0,S=0,T=0;
    for(int i=0;i<nt;i++){int d,j; Z v; if(!(f>>d>>j>>v))return 3;
      int s=(d-j)/2,b=(d+j)/2; low=min(low,s);S=max(S,s);T=max(T,b);
      p.push_back({s,b,j,v});}
    vector<Z> a(k+1); a[0]=1;
    for(int j=1;j<=k;j++)a[j]=j*a[j-1];
    int t=0;
    if(FILE*g=fopen(cp.c_str(),"rb")){
      if(fread(&t,sizeof(t),1,g)!=1||t<0||t>n+low)return 4;
      for(auto&z:a)load(g,z);
      fclose(g);
    }
    for(auto&z:a)mpz_realloc2(z.get_mpz_t(),8UL*(n+S+k)+256);
    auto step=[&](){
      ++t; mpz_mul_ui(a[0].get_mpz_t(),a[1].get_mpz_t(),k);
      for(int j=1;j<k;j++){
        auto v=a[j].get_mpz_t();
        mpz_mul_ui(v,a[j+1].get_mpz_t(),(unsigned long)t*(k-j));
        mpz_divexact_ui(v,v,t+j);
        if(j==1)mpz_add(v,v,a[0].get_mpz_t());
        else mpz_addmul_ui(v,a[j-1].get_mpz_t(),j);
      }
      mpz_mul_ui(a[k].get_mpz_t(),a[k-1].get_mpz_t(),k);
    };
    auto start=Clock::now(); int initial=t;
    while(t<n+low){
      if(t%256==0 && Clock::now()>=deadline){
        string tmp=cp+".part"; FILE*g=fopen(tmp.c_str(),"wb");if(!g)return 5;
        if(fwrite(&t,sizeof(t),1,g)!=1)return 6;
        for(auto&z:a)store(g,z);
        if(fclose(g)||rename(tmp.c_str(),cp.c_str()))return 7;
        cout<<"checkpoint k="<<k<<" t="<<t<<" of "<<n+low<<endl;return 0;
      }
      step();
    }
    vector<Z> wa(S-low+1),wb(T+1); wa.back()=1;wb.back()=1;
    for(int i=S;i>low;i--)wa[i-1-low]=wa[i-low]*(n+i);
    for(int i=T;i>0;i--)wb[i-1]=wb[i]*(n+i);
    Z sum=0;
    while(true){
      for(auto&e:p)if(t==n+e.s){
        Z w=wa[e.s-low]*wb[e.b]*e.v;
        mpz_addmul(sum.get_mpz_t(),w.get_mpz_t(),a[e.j].get_mpz_t());
      }
      if(t==n+S)break;step();
    }
    Z den=wa[-low]*wb[0];
    if(sum<=0||!mpz_divisible_p(sum.get_mpz_t(),den.get_mpz_t()))return 8;
    mpz_divexact(sum.get_mpz_t(),sum.get_mpz_t(),den.get_mpz_t());
    string tmp=out+".part";FILE*g=fopen(tmp.c_str(),"wb");if(!g)return 9;
    store(g,sum);if(fclose(g)||rename(tmp.c_str(),out.c_str()))return 10;
    remove(cp.c_str());
    cout<<"completed n="<<n<<" k="<<k<<" bits="<<mpz_sizeinbase(sum.get_mpz_t(),2)
        <<" from t="<<initial<<" seconds="<<chrono::duration<double>(Clock::now()-start).count()<<endl;
  }
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
exe = str(wd/"moving_counts")
subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe,"-lgmpxx","-lgmp"],
               input=src,text=True,check=True)
def read_count(n,k):
    b=(wd/f"moving_{n}_{k}.count").read_bytes()
    assert int.from_bytes(b[:4],"big",signed=True)==len(b)-4
    return int.from_bytes(b[4:],"big")
def partitions(n,cap):
    if not n:
        yield ()
    for h in range(min(n,cap),0,-1):
        for tail in partitions(n-h,h):
            yield (h,)+tail
u=[0]*19
for lam in partitions(18,18):
    hooks=prod(x-j+sum(y>j for y in lam[i+1:])
               for i,x in enumerate(lam) for j in range(x))
    f,rem=divmod(factorial(18),hooks)
    assert rem==0
    u[lam[0]]+=f*f
assert sum(u)==factorial(18)
subprocess.run([exe,"18","5"],cwd=wd,check=True)
assert all(read_count(18,k)==sum(u[:k+1]) for k in range(12,16))
print("All four operators agree with independent squared hook sums at n=18.",flush=True)
n=8**6
subprocess.run([exe,str(n),"260"],cwd=wd,check=True,timeout=280)
if all((wd/f"moving_{n}_{k}.count").exists() for k in range(12,16)):
    us=[read_count(n,k) for k in range(12,16)]
    a,b,c=[y-x for x,y in zip(us,us[1:])]
    assert min(a,b,c)>0
    x,y=a*c,b*b
    e=y.bit_length()-x.bit_length()
    if (x<<e)<y:e+=1
    print("moving n,k:",n,14,"8ac<=3b²:",8*x<=3*y,
          "normalizing binary exponent:",e,"floor(10^15 * 2^e * q):",((10**15*x)<<e)//y)
```
