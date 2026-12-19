```python
import os, shutil, subprocess, tempfile

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <map>
#include <random>
#include <vector>
using namespace std;
using U=unsigned long long;
using P=array<U,6>;
int wt(U x){return __builtin_popcountll(x);}
U bit(int i){return 1ULL<<i;}
bool near(U x,U y,int e){return (e>>wt(x^y))&1;}
bool valid(const P &p,int a,int b,int e){
  for(int i=0;i<6;i++){
    if(wt(p[i])<a||wt(p[i])>b)return false;
    for(int j=0;j<i;j++)
      if(p[i]==p[j]||near(p[i],p[j],e)!=(j==i-1))return false;
  }
  return true;
}
struct Limit{};
struct Search{
  int n,a,b,e,left=0;
  P p{},cert{};
  template<class F> bool extend(int d,F f){
    U cell[64]={bit(n)-1}; int m=1;
    for(int i=0;i<d;i++){
      int old=m;
      for(int j=0;j<old;j++){
        U z=cell[j]&p[i];
        if(z&&z!=cell[j]){cell[j]^=z;cell[m++]=z;}
      }
    }
    int suf[65]={};
    for(int j=m-1;j>=0;j--)suf[j]=suf[j+1]+wt(cell[j]);
    auto gen=[&](auto &self,int j,int w,U x)->bool{
      if(w+suf[j]<a)return false;
      if(j==m||w==b){if(--left<0)throw Limit{};return f(x);}
      U z=cell[j];
      for(;;){
        if(self(self,j+1,w,x))return true;
        if(!z||w==b)break;
        U h=z&-z;z^=h;x|=h;w++;
      }
      return false;
    };
    return gen(gen,0,0,0);
  }
  bool path(int d){
    if(d==6){cert=p;return true;}
    return extend(d,[&](U x){
      for(int i=d-1;i>=0;i--)
        if(p[i]==x||near(p[i],x,e)!=(i==d-1))return false;
      p[d]=x;return path(d+1);
    });
  }
  bool escape(){return extend(3,[&](U x){
    return !near(x,p[0],e)&&!near(x,p[1],e)&&!near(x,p[2],e);
  });}
  bool dom(int d){
    if(d==3){if(escape())return false;cert=p;return true;}
    return extend(d,[&](U x){
      if(d&&wt(x)<wt(p[d-1]))return false;
      p[d]=x;return dom(d+1);
    });
  }
  int test(bool wantpath,int budget){
    left=budget;
    try{return wantpath?path(0):dom(0);}catch(Limit&){return -1;}
  }
};

// Sample only to discover positive path certificates. Failure is inconclusive.
bool sample(Search &s){
  using W=__uint128_t;
  mt19937 gen(239+s.e+301*s.a+711*s.n);
  for(int trial=0;trial<12;trial++){
    vector<U> V;
    for(int i=0;i<170;i++){
      U x=0; int w=s.a+gen()%(s.b-s.a+1);
      while(wt(x)<w)x|=bit(gen()%s.n);
      V.push_back(x);
    }
    sort(V.begin(),V.end()); V.erase(unique(V.begin(),V.end()),V.end());
    shuffle(V.begin(),V.end(),gen); if(V.size()>120)V.resize(120);
    int m=V.size(), budget=30000;
    W N[120]={},full=(W(1)<<m)-1;
    for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(near(V[i],V[j],s.e)){
      N[i]|=W(1)<<j;N[j]|=W(1)<<i;
    }
    auto dfs=[&](auto &self,int d,W choices,W allowed)->bool{
      if(!choices||budget<=0)return false;
      while(choices&&budget-->0){
        U low=(U)choices;
        int i=low?__builtin_ctzll(low):64+__builtin_ctzll((U)(choices>>64));
        W h=W(1)<<i;choices^=h;s.cert[d]=V[i];
        if(d==5)return true;
        if(self(self,d+1,allowed&N[i],allowed&~(N[i]|h)))return true;
      }
      return false;
    };
    if(dfs(dfs,0,full,full))return true;
  }
  return false;
}

// Exact capture attractor for small graphs, with simultaneous cop moves
// factored into commuting existential moves on the individual tuple axes.
int small_game(int n,int a,int b,int e){
  static map<array<int,4>,int> memo;
  e &= (1<<(n+1))-1;
  array<int,4> key{n,a,b,e};
  auto it=memo.find(key);if(it!=memo.end())return it->second;
  vector<U> V;
  for(int x=0;x<(1<<n);x++)if(a<=wt(x)&&wt(x)<=b)V.push_back(x);
  int m=V.size();U all=bit(m)-1;
  vector<U>N(m);
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(near(V[i],V[j],e))N[i]|=bit(j);
  for(int c=1,L=m;c<=3;c++,L*=m){
    vector<U>w(L),x(L),y(L);
    for(int t=0;t<L;t++){
      int v=t;
      for(int j=0;j<c;j++,v/=m)w[t]|=N[v%m];
    }
    for(;;){
      if(find(w.begin(),w.end(),all)!=w.end()){
        printf("game n=%d [%d,%d] closedDistanceMask=%d exact_c=%d\n",n,a,b,e,c);
        return memo[key]=c;
      }
      for(int t=0;t<L;t++){
        U bad=all^w[t],blocked=0;
        while(bad){blocked|=N[__builtin_ctzll(bad)];bad&=bad-1;}
        x[t]=all^blocked;
      }
      for(int stride=1,j=0;j<c;j++,stride*=m){
        for(int t=0;t<L;t++){
          int v=t/stride%m,base=t-v*stride;U z=N[v],u=0;
          while(z){u|=x[base+stride*__builtin_ctzll(z)];z&=z-1;}
          y[t]=u;
        }
        x.swap(y);
      }
      bool changed=false;
      for(int t=0;t<L;t++)if(x[t]&~w[t]){changed=true;w[t]|=x[t];}
      if(!changed)break;
    }
  }
  return memo[key]=4; // lower bound, not an assertion that four suffice
}

// Three disjoint pairs start. For an initially safe singleton, move the
// first cop to a pair containing it; the stationary two cover its pair moves.
bool pair_tactic(int n){
  U C[]={3,12,48};
  vector<U> V;
  for(int i=0;i<n;i++){
    V.push_back(bit(i));for(int j=0;j<i;j++)V.push_back(bit(i)|bit(j));
  }
  for(U r:V){
    if(near(r,C[0],19)||near(r,C[1],19)||near(r,C[2],19))continue;
    bool ok=false;
    for(U z:V)if((z&r)==r&&wt(z)==2&&near(C[0],z,19)){
      bool safe=false;
      for(U x:V)if(near(x,r,19)&&!near(x,z,19)&&!near(x,C[1],19)&&!near(x,C[2],19))
        {safe=true;break;}
      if(!safe){ok=true;break;}
    }
    if(!ok)return false;
  }
  return true;
}

int main(){
  using Clock=chrono::steady_clock;auto begin=Clock::now();
  vector<P> warm;
  for(int l=1;l<=6;l++){
    U B=bit(l)-1,D=B<<l,F=(D^bit(2*l-1))|bit(2*l);
    warm.push_back({B|bit(2*l+1),B,B|bit(2*l-1),D,D|bit(2*l),F});
  }
  assert(valid(warm[4],4,6,683));
  printf("hard-case P6 at n=12 [4,6] E=683:");
  for(U u:warm[4])printf(" %llu",u);
  puts("");fflush(stdout);
  for(int b=1;b<=7;b++){
    long long pc=0,dc=0,gc=0,tc=0,un=0,pars=0;
    int cap=6*b,Q=1<<(2*b-1);
    for(int a=0;a<b;a++){
      vector<int> threshold(Q,cap+1);
      auto learn=[&](const P &p){
        int need=0,ban=0;U support=0;
        for(int i=0;i<6;i++){
          if(wt(p[i])<a||wt(p[i])>b)return;
          support|=p[i];
          for(int j=0;j<i;j++){
            if(p[i]==p[j])return;
            (j+1==i?need:ban)|=1<<wt(p[i]^p[j]);
          }
        }
        if((ban&2)||(need&ban))return;
        int free=(Q-1)&~((need|ban)>>2),force=need>>2;
        for(int q=free;;q=(q-1)&free){
          threshold[force|q]=min(threshold[force|q],wt(support));
          if(!q)break;
        }
      };
      for(auto &p:warm)learn(p);
      for(int q=0;q<Q;q++){
        if((q&31)==0&&chrono::duration<double>(Clock::now()-begin).count()>263){
          printf("partial b=%d complete(a,D)=%lld P6=%lld dom=%lld game=%lld tactic=%lld undecided=%lld\n",
                 b,pars,pc,dc,gc,tc,un);return 0;
        }
        int e=3|(q<<2);
        for(int n=a+b;n<=cap;n++){
          int rem=cap-n+1,req=(1<<(a+b+1))-1;
          if(threshold[q]<=n){pc+=rem;break;}
          if((e&req)==req){dc+=rem;break;}
          Search s{n,a,b,e};
          int path=s.test(true,3500);
          int dom=path==1?-1:s.test(false,22000);
          if(path<0&&dom!=1)path=s.test(true,140000);
          if(path!=1&&dom<0)dom=s.test(false,250000);
          if(path<0&&dom!=1&&sample(s))path=1;
          if(path==1){
            assert(valid(s.cert,a,b,e));learn(s.cert);
            assert(threshold[q]<=n);pc+=rem;break;
          }
          if(dom==1){
            s.p=s.cert;s.n=cap;s.left=350000;
            bool lifts=false;try{lifts=!s.escape();}catch(Limit&){}
            if(lifts){dc+=rem;break;}
            dc++;continue;
          }
          if(n<=5&&small_game(n,a,b,e)<=3){gc++;continue;}
          if(n>=6&&a==1&&b==2&&e==19&&pair_tactic(n)){tc++;continue;}
          if(un<35)printf("UNDECIDED n=%d [%d,%d] E=%d path=%d dom=%d\n",n,a,b,e,path,dom);
          un++;
        }
        pars++;
      }
    }
    printf("complete b=%d (a,D)=%lld P6=%lld dom=%lld game=%lld tactic=%lld undecided=%lld\n",
           b,pars,pc,dc,gc,tc,un);fflush(stdout);
  }
}
'''
cc=next((shutil.which(x) for x in ('g++','clang++','c++') if shutil.which(x)),None)
if cc:
    with tempfile.TemporaryDirectory() as td:
        exe=os.path.join(td,'audit')
        subprocess.run([cc,'-x','c++','-std=c++17','-O3','-o',exe,'-'],
                       input=src,text=True,check=True)
        subprocess.run([exe],check=True)
else:
    p=(2079,31,543,992,2016,1504)
    print("P6 witness:",p, "pair distances:",
          [[(x^y).bit_count() for y in p] for x in p])
```
