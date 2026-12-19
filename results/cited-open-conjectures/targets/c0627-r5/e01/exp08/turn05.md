```python
from math import comb
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Independent indexed count for the exceptional model printed in run 1.
q, r = 9, 5
caps = [(0,0),(8,8),(8,0),(8,8),(5,8),(8,8),(8,8)]
T = r*q
counts = [0]*(T+1)
for x,y in product(range(-8,9),repeat=2):
    dp = [1]+[0]*T
    for h,((a,b),v) in enumerate(zip(caps,[x+2*y,-x,-x-y,-y,-y,x,y])):
        opts = [(p+n,comb(a,p)*comb(b,n)) for p in range(a+1) for n in range(b+1)
                if ((p-n-v)%q==0 if h<r else p-n==v)]
        if not opts:
            break
        nxt = [0]*(T+1)
        for t,w in opts:
            for l in range(T-t+1):
                nxt[t+l] += dp[l]*w
        dp = nxt
    else:
        counts = [a+b for a,b in zip(counts,dp)]
assert counts[0]==1 and counts[9]==0
print("85-term example: exact indexed N9, N45 =",counts[9],counts[45],flush=True)

source = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
const auto start=Clock::now();
double now(){return chrono::duration<double>(Clock::now()-start).count();}
using A=array<int,24>;
using V=array<int,12>;
struct Row{V slot{},mag{};int L;};
struct Test{
  int q,i,j,k,r,m,T,D,C,learned=0;
  long long nodes=0;
  double end;
  vector<Row> rows;
  set<V> seen;
  vector<pair<int,int>> order;
  A answer{};
  Test(int Q,int I,int J,int K,double seconds):
    q(Q),i(I),j(J),k(K),r(1+i+j+k),m(r+2),T(r*q),
    D(4*(q-1)-r),C(T-4*(q-1)),end(min(now()+seconds,243.0)){
    // Orient and reorder directions so the four difference classes are
    // central, x (i+1 copies), x+y (j copies), y (k+1 copies).
    // Permuting pairs inside each class preserves the relation modulo q.
    order.push_back({0,1}); // simultaneous sign reversal
    int f=1;
    for(int n:{i+1,j,k+1}){
      for(int h=f;h<f+n-1;h++)order.push_back({2*h,2*h+2});
      f+=n;
    }
  }
  int center(int z){z%=q;if(z<0)z+=q;return z>q/2?z-q:z;}
  V raw(int x,int y){
    V v{};v[0]=center((i+j-1)*x+(j+k-1)*y);
    int h=1;
    for(int t=0;t<i+1;t++)v[h++]=center(x);
    for(int t=0;t<j;t++)v[h++]=center(x+y);
    for(int t=0;t<k+1;t++)v[h++]=center(y);
    return v;
  }
  void add(V d){
    int L=0;for(int z:d)L+=abs(z);
    if(!(L%2) || L>T || !seen.insert(d).second)return;
    Row row;row.L=L;
    for(int h=0;h<m;h++){row.slot[h]=2*h+(d[h]<0);row.mag[h]=abs(d[h]);}
    rows.push_back(row);
  }
  void build(){
    for(auto [a,b]:vector<pair<int,int>>{{1,0},{0,1},{1,1},{1,-1},{1,2},
           {2,1},{1,-2},{2,-1},{j+k-1,1-i-j}}){
      for(int t=1;t<q;t++){
        V v=raw(a*t,b*t);add(v);
        for(int h=0;h<m;h++)if(v[h]){
          V w=v;w[h]+=w[h]>0?-q:q;add(w);
        }
      }
    }
    sort(rows.begin(),rows.end(),[](auto& a,auto& b){return a.L<b.L;});
  }
  bool exact(const A& l){
    // Full lift separation at a single deficit tuple. Only x,y modulo q
    // are fixed; the two extra directions also take all their lifts.
    for(int x=0;x<q;x++)for(int y=0;y<q;y++){
      V v=raw(x,y),d{};
      auto rec=[&](auto& self,int h,int L,int H)->bool{
        if(L>T)return false;
        if(h==m){
          if(L%2 && H>=T){add(d);return true;}
          return false;
        }
        int a=q-1-l[2*h],b=q-1-l[2*h+1];
        for(int z=(v[h]+b+2*q)%q-b;z<=a;z+=q){
          d[h]=z;
          if(self(self,h+1,L+abs(z),H+min(2*a-z,2*b+z)))return true;
        }
        return false;
      };
      if(rec(rec,0,0,0))return true;
    }
    return false;
  }
  int dfs(A lo,A hi){
    if((++nodes%128)==1 && now()>end)return -1;
    while(true){
      int sl=0,sh=0;
      for(auto [a,b]:order)hi[b]=min(hi[b],hi[a]);
      for(auto it=order.rbegin();it!=order.rend();it++)
        lo[it->first]=max(lo[it->first],lo[it->second]);
      for(int s=0;s<2*m;s++){sl+=lo[s];sh+=hi[s];if(lo[s]>hi[s])return 0;}
      if(sl>D || sh<D)return 0;
      int rem=D-sl;
      for(int s=0;s<2*m;s++){
        int l=lo[s],h=hi[s];
        hi[s]=min(h,l+rem);lo[s]=max(l,h-(sh-D));
      }
      sl=0;for(int s=0;s<2*m;s++)sl+=lo[s];
      rem=D-sl;if(rem<0)return 0;
      bool forced=false;
      int best=99,score=-1,checked=0;V bs{},bv{};
      A force=lo;
      for(const auto& row:rows){
        int cnt=0,price=q+1,W=0,U=0;
        bool blocked=false;
        V ss{},vv{};
        for(int h=0;h<m;h++){
          int s=row.slot[h],z=row.mag[h],c=q-z;
          if(lo[s]>=c){blocked=true;break;}
          W+=min(lo[s^1],lo[s]+z);
          // Conditional on fitting this row, neither signed deficit can
          // charge more than q-1-z to the maximum-length formula.
          U+=min(q-1-z,max(hi[s],hi[s^1]-z));
          if(c<=hi[s] && c-lo[s]<=rem){
            ss[cnt]=s;vv[cnt++]=c;price=min(price,c-lo[s]);
          }
        }
        if(blocked)continue;
        if(row.L>C+2*W && 2*m*(q-1)-row.L-2*U<T)continue;
        if(!cnt)return 0;
        if(cnt==1){
          force[ss[0]]=max(force[ss[0]],vv[0]);forced=true;
          continue;
        }
        if(cnt<best || (cnt==best && price>score)){
          best=cnt;score=price;bs=ss;bv=vv;
        }
        if(++checked>90 && best<=3)break;
      }
      if(forced){lo=force;continue;}
      if(best<99){
        for(int z=0;z<best;z++){
          int s=bs[z],v=bv[z]; A l=lo;l[s]=v;
          int ans=dfs(l,hi);if(ans)return ans;
          hi[s]=v-1;
        }
        return 0;
      }
      if(!rem){
        if(!exact(lo)){answer=lo;return 1;}
        learned++;continue;
      }
      int s=0;
      for(int t=1;t<2*m;t++)if(hi[t]-lo[t]>hi[s]-lo[s])s=t;
      int w=hi[s]-lo[s];
      if(w<=0)return 0;
      int mid=lo[s]+(w+1)/2;
      A l=lo;l[s]=mid;int ans=dfs(l,hi);if(ans)return ans;
      hi[s]=mid-1;return dfs(lo,hi);
    }
  }
  int run(){
    build();A lo{},hi{};hi.fill(q-1);
    int ans=dfs(lo,hi);
    cout<<q<<" ("<<i<<","<<j<<","<<k<<") "
        <<(ans<0?"limit":ans?"CANDIDATE":"closed")<<" nodes="<<nodes
        <<" rows="<<rows.size()<<" learned="<<learned<<" elapsed="<<int(now())<<endl;
    if(ans==1){
      cout<<"oriented capacities central, x-class, x+y-class, y-class:";
      for(int h=0;h<m;h++)cout<<" ("<<q-1-answer[2*h]<<","<<q-1-answer[2*h+1]<<")";
      cout<<endl;
    }
    return ans;
  }
};
int main(){
  for(auto [q,r,b]:vector<array<int,3>>{{27,5,4},{81,5,52},{81,7,9},
                                         {243,5,28},{243,7,5}}){
    for(int i=1;i<r-2;i++)for(int j=1;j<r-1-i;j++){
      int k=r-1-i-j;if(i>k)continue;
      Test t(q,i,j,k,b);if(t.run()==1 || now()>242)return 0;
    }
  }
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/"cover.cpp").write_text(source)
    subprocess.run(["c++","-std=c++17","-O3",str(p/"cover.cpp"),"-o",str(p/"cover")],check=True)
    subprocess.run([str(p/"cover")],check=True,timeout=266)
```
