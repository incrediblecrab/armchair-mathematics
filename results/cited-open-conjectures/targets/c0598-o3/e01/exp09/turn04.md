```python
import os, shutil, subprocess, tempfile

# Test the cases where no fold helps as well. A P6 on [n] persists on
# larger ground sets. A fixed dominating triple on [6b] persists too:
# the triple and any proposed uncovered robber use at most 4b coordinates.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned long long;
int wt(U x){return __builtin_popcountll(x);}
struct Limit{};
struct Search {
  int n,a,b,E; long long left;
  U p[7]={},cert[6]={};
  bool near(U x,U y){return (E>>wt(x^y))&1;}
  // Every orbit of a new set under permutations fixing p[0..d)
  // has a representative taking an initial segment of each Venn cell.
  template<class F>
  bool extend(int d,F f){
    U cell[64]={(1ULL<<n)-1}; int m=1;
    for(int t=0;t<d;t++){
      int old=m;
      for(int j=0;j<old;j++){
        U z=cell[j]&p[t];
        if(z && z!=cell[j]){cell[j]^=z;cell[m++]=z;}
      }
    }
    int suffix[65]={};
    for(int j=m-1;j>=0;j--)suffix[j]=suffix[j+1]+wt(cell[j]);
    auto gen=[&](auto &self,int j,int w,U x)->bool{
      if(w+suffix[j]<a)return false;
      if(j==m || w==b){
        if(--left<0)throw Limit{};
        return f(x);
      }
      U rem=cell[j];
      for(;;){
        if(self(self,j+1,w,x))return true;
        if(!rem || w==b)break;
        U h=rem&-rem; rem^=h; x|=h; w++;
      }
      return false;
    };
    return gen(gen,0,0,0);
  }
  bool path(int d){
    if(d==6){copy(p,p+6,cert);return true;}
    return extend(d,[&](U x){
      for(int i=d-1;i>=0;i--)
        if(p[i]==x || near(x,p[i])!=(i==d-1))return false;
      p[d]=x;return path(d+1);
    });
  }
  bool uncovered(){
    return extend(3,[&](U x){
      return !near(x,p[0])&&!near(x,p[1])&&!near(x,p[2]);
    });
  }
  bool dom(int d){
    if(d==3){
      if(uncovered())return false;
      copy(p,p+3,cert);return true;
    }
    return extend(d,[&](U x){
      if(d && wt(x)<wt(p[d-1]))return false;
      p[d]=x;return dom(d+1);
    });
  }
  int tryit(bool wantpath,int budget){
    left=budget;
    try{return wantpath ? path(0):dom(0);}
    catch(Limit&){return -1;}
  }
};
int main(){
  using clock=chrono::steady_clock;
  auto start=clock::now();
  for(int b=1;b<=7;b++){
    long long pars=0,pc=0,dc=0,un=0,provenfree=0;
    for(int q=0;q<(1<<(2*b-1));q++) for(int a=0;a<b;a++){
      if(chrono::duration<double>(clock::now()-start).count()>217){
        printf("partial b=%d complete (a,D)=%lld P6=%lld dom=%lld unresolved=%lld\n",
               b,pars,pc,dc,un);return 0;
      }
      int E=3|(q<<2), cap=6*b;
      for(int n=a+b;n<=cap;n++){
        int rem=cap-n+1;
        if((E&((1<<(a+b+1))-1))==((1<<(a+b+1))-1)){
          dc+=rem;break;
        }
        Search s{n,a,b,E,0};
        int path=s.tryit(true,3500);
        if(path==1){pc+=rem;break;}
        int dom=s.tryit(false,22000);
        if(dom!=1 && path<0)path=s.tryit(true,140000);
        if(path==1){pc+=rem;break;}
        if(dom<0)dom=s.tryit(false,250000);
        if(path==0)provenfree++;
        if(dom==1){
          copy(s.cert,s.cert+3,s.p);
          s.n=cap;s.left=350000;
          bool lifts=false;
          try{lifts=!s.uncovered();}catch(Limit&){}
          if(lifts){dc+=rem;break;}
          dc++;
        }else{
          un++;
          if(un<=14)
            printf("residual n=%d a=%d b=%d E=%d path=%d dom=%d (0=no,-1=budget)\n",
                   n,a,b,E,path,dom);
        }
      }
      pars++;
    }
    printf("b=%d (a,D)=%lld P6=%lld dom=%lld unresolved=%lld directly_proved_P6free=%lld\n",
           b,pars,pc,dc,un,provenfree);
    fflush(stdout);
  }
}
'''
cc=next((shutil.which(x) for x in ('g++','clang++','c++') if shutil.which(x)),None)
if cc:
    with tempfile.TemporaryDirectory() as td:
        exe=os.path.join(td,'certscan')
        subprocess.run([cc,'-x','c++','-std=c++17','-O3','-o',exe,'-'],
                       input=src,text=True,check=True)
        subprocess.run([exe],check=True)
else:
    print("C++ compiler unavailable")
```
