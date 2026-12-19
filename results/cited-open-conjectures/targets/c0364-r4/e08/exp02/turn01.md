```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="lr_ballot_"))
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <unordered_map>
#include <vector>
using namespace std;
using K=uint64_t;
struct Shape { array<int,8> r,g; };
struct Search {
  Shape s;
  int r[8],g[8],a[8][8]{},c[8]{},mu[8]{},tail[9]{};
  bool fixed=false, stopFirst=false;
  unordered_map<K,unsigned char> base;
  vector<array<int,64>> saved;
  K key() const {
    K k=0;
    for(int j=7;j>=0;--j) k=(k<<6)|c[j];
    return k;
  }
  bool rows(int i) {
    if(i==8) {
      if(!fixed) {
        if(c[1]>=s.r[0]+1) {
          auto &v=base[key()];
          if(v<7) ++v;
        }
      } else {
        array<int,64> tab{};
        for(int p=0;p<8;++p) for(int j=0;j<=p;++j) tab[8*p+j]=a[p][j];
        saved.push_back(tab);
      }
      return fixed && stopFirst;
    }
    if(fixed) {
      int demand=0;
      for(int j=7;j>=0;--j) {
        demand+=mu[j]-c[j];
        if(demand>tail[max(i,j)]) return false;
      }
    }
    int lim=i ? g[i-1]+r[i-1] : r[0];
    return letters(i,i,r[i],lim);
  }
  bool letters(int i,int j,int rem,int lim) {
    if(rem>lim) return false; // lower entries <= j+1 need upper entries < j+1
    int hi=rem, lo=j?0:rem;
    if(j) hi=min(hi,c[j-1]-c[j]); // right-to-left ballot, before reading this row
    if(fixed) {
      hi=min(hi,mu[j]-c[j]);
      if(i==7) lo=max(lo,mu[j]-c[j]);
    }
    for(int q=lo;q<=hi;++q) {
      a[i][j]=q; c[j]+=q;
      bool hit=j ? letters(i,j-1,rem-q,lim-(i?a[i-1][j-1]:0)) : rows(i+1);
      c[j]-=q;
      if(hit) return true;
    }
    return false;
  }
  void init(int m) {
    for(int i=7;i>=0;--i) {
      r[i]=m*s.r[i]; g[i]=m*s.g[i]; tail[i]=tail[i+1]+r[i];
      c[i]=0; fill(a[i],a[i]+8,0);
    }
    saved.clear();
  }
  void unkey(K k,int m) {
    for(int j=0;j<8;++j,k>>=6) mu[j]=m*int(k&63);
  }
  bool planted(K k) {
    init(2); fixed=stopFirst=true; unkey(k,2);
    int t=s.r[0];
    a[0][0]=2*t; a[1][0]=1; a[1][1]=2*t-1; a[2][1]=2;
    c[0]=c[1]=2*t+1;
    return rows(3);
  }
  void print(K k,int n,const array<int,64>& w) {
    cout<<"base="<<n<<" r="; for(int v:s.r) cout<<v<<',';
    cout<<" gaps="; for(int i=0;i<7;++i) cout<<s.g[i]<<',';
    unkey(k,1); cout<<" mu="; for(int v:mu) cout<<v<<',';
    auto show=[](const array<int,64>& T) {
      for(int i=0;i<8;++i) {
        cout<<'/';
        for(int j=0;j<=i;++j) for(int h=0;h<T[i*8+j];++h) cout<<j+1;
      }
    };
    cout<<" doubled=";show(w);cout<<'\n';
    if(n==3) {
      init(1);fixed=true;stopFirst=false;rows(0);
      if(saved.size()!=3) abort();
      bool coll=false;
      for(int b=0;b<3;++b) {
        bool mid=true;
        for(int j=0;j<64;++j)
          mid &= 2*saved[b][j]==saved[(b+1)%3][j]+saved[(b+2)%3][j];
        coll|=mid;
      }
      for(auto &T:saved) {cout<<"base_tableau=";show(T);cout<<'\n';}
      cout<<"noncollinear="<<!coll<<'\n';
      if(!coll) {cout.flush();exit(0);}
    }
    cout.flush();
  }
};
int main(int argc,char** argv) {
  if(argc!=9) return 2;
  int R=atoi(argv[1]),tl=atoi(argv[2]),th=atoi(argv[3]),gm=atoi(argv[4]);
  int num=atoi(argv[5]),seed=atoi(argv[6]),sec=atoi(argv[7]),ctrl=atoi(argv[8]);
  mt19937 gen(seed); vector<Shape> all;
  for(int t=tl;t<=th;++t) {
    Shape s{};s.r={t,t,1,1,1,1,1,1};s.g[1]=1;
    auto build=[&](auto &&self,int i)->void {
      if(i==8) {all.push_back(s);return;}
      for(s.r[i]=1;s.r[i]<=R;++s.r[i]) {
        for(s.g[i-1]=max(0,s.r[i]-s.r[i-1]);s.g[i-1]<=s.r[i];++s.g[i-1])
          self(self,i+1);
      }
    };
    for(s.g[0]=1;s.g[0]<=(gm?t:1);++s.g[0]) build(build,3);
  }
  shuffle(all.begin(),all.end(),gen);
  int total=all.size();
  if(num>0 && int(all.size())>num) all.resize(num);
  auto start=chrono::steady_clock::now();
  long long shapes=0,hist[8]{},attempt[8]{},hit[8]{};
  int best=8;
  cout<<"shape_universe="<<total<<" scheduled="<<all.size()<<endl;
  for(auto &s:all) {
    Search e;e.s=s;e.init(1);e.rows(0);
    for(auto kv:e.base) {
      int n=kv.second;
      ++hist[n];
      if(n!=3 && !(ctrl && n<=6 && n<best)) continue;
      ++attempt[n];
      if(e.planted(kv.first)) {
        ++hit[n];best=min(best,n);
        auto w=e.saved.at(0);e.print(kv.first,n,w);
      }
    }
    ++shapes;
    if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>sec) break;
  }
  cout<<"completed_shapes="<<shapes<<" hist_by_base_count_1_to_6_then_7plus=";
  for(int n=1;n<=7;++n)cout<<hist[n]<<',';
  cout<<"\nplanted_tests_by_base_count=";for(int n=1;n<=6;++n)cout<<attempt[n]<<',';
  cout<<"\nplanted_hits_by_base_count=";for(int n=1;n<=6;++n)cout<<hit[n]<<',';
  cout<<endl;
}
'''
(work/"probe.cpp").write_text(src)
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler, "C++ compiler unavailable"
subprocess.run([compiler, "-O3", "-std=c++17", str(work/"probe.cpp"), "-o", str(work/"probe")], check=True)
print("work:", work, flush=True)
subprocess.run([str(work/"probe"), "2","2","6","1","0","48371","235","1"], check=True, timeout=270)
```
