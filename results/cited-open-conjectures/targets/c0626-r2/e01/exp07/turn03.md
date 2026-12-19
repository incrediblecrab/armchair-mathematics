```python
from itertools import product
from collections import Counter
import numpy as np
import subprocess, tempfile, pathlib, shutil

# Independent exhaustive q=4 base for support 2. A bit indexed by the
# 14 base-4 digits records whether those capacities dominate a witness.
def base4():
    q=4
    good=np.zeros(4**14//64,np.uint64)
    def mark(i,room,left,idx):
        if i==7:
            if not left:
                good[idx>>6] |= np.uint64(1<<(idx%64))
            return
        stride=(1<<(2*i))+(1<<(2*(7+i)))
        for x in range(max(0,left-sum(room[i+1:])),min(left,room[i])+1):
            mark(i+1,room,left-x,idx+x*stride)
    for a,b in product(range(q),repeat=2):
        residues=[x%q for x in (-a-b,-a-b,-a,-a,a,3*a+b,b)]
        for d in product(*[(r,r-q) if r else (0,) for r in residues]):
            if (sum(d)-q)%(2*q): continue
            left=(5*q-sum(map(abs,d)))//2
            room=[q-1-abs(x) for x in d]
            if not 0<=left<=sum(room): continue
            digits=[max(0,x) for x in d]+[max(0,-x) for x in d]
            mark(0,room,left,sum(x<<(2*i) for i,x in enumerate(digits)))
    masks=[]
    for i in range(3):
        stride=4**i
        mask=np.uint64(sum(1<<j for j in range(64) if j//stride%4!=3))
        masks.append(mask)
        for _ in range(3): good |= (good & mask)<<np.uint64(stride)
    for i in range(3,14):
        v=good.reshape(-1,4,4**(i-3))
        for j in (1,2,3): v[:,j,:] |= v[:,j-1,:]
    corners=~good
    for i,mask in enumerate(masks):
        corners &= (good>>np.uint64(4**i)) | ~mask
    for i in range(3,14):
        v=corners.reshape(-1,4,4**(i-3))
        v[:,:3,:] &= good.reshape(v.shape)[:,1:,:]
    def canon(c):
        def form(a,b):
            p=list(zip(a,b))
            p=sorted(p[:2])+sorted(p[2:4])+p[4:]
            return tuple(x for x,y in p)+tuple(y for x,y in p)
        return min(form(c[:7],c[7:]),form(c[7:],c[:7]))
    roots=set()
    raw=Counter()
    for block in np.flatnonzero(corners):
        bits=int(corners[block])
        while bits:
            bit=bits&-bits
            idx=int(block)*64+bit.bit_length()-1
            c=tuple((idx>>(2*i))&3 for i in range(14))
            if sum(c)>=27:
                raw[40-sum(c)]+=1
                roots.add(canon(c))
            bits-=bit
    print("q=4 raw maximal bad corners in closed band:",sorted(raw.items()),
          "orbits:", sorted(Counter(40-sum(c) for c in roots).items()),flush=True)
    return sorted(roots)

parents=base4()
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using C=array<int,14>;
using Seven=array<int,7>;
int Q,threshold;
long long visits,positive,negative;
bool timed;
chrono::steady_clock::time_point deadline;
set<C> seen,ans;
int total(const C&c){return accumulate(c.begin(),c.end(),0);}
C canon(C c){
  C best;
  for(int f=0;f<2;f++){
    for(int i:{0,2}) if(make_pair(c[i],c[7+i])>make_pair(c[i+1],c[8+i])){
      swap(c[i],c[i+1]);swap(c[7+i],c[8+i]);
    }
    if(!f || c<best) best=c;
    for(int i=0;i<7;i++)swap(c[i],c[i+7]);
  }
  return best;
}
struct Row{Seven p,b;int r,key;};
vector<Row> rows;
void make_rows(){
  rows.clear();
  for(int a=0;a<Q;a++)for(int b=0;b<Q;b++){
    Seven res={-a-b,-a-b,-a,-a,a,3*a+b,b};
    for(auto &x:res)x=(x%Q+Q)%Q;
    for(int mask=0;mask<128;mask++){
      Row u{};int sd=0,sa=0;
      bool ok=true;
      for(int i=0;i<7;i++){
        int d=res[i];
        if((mask>>i)&1){if(!d){ok=false;break;} d-=Q;}
        sd+=d;sa+=abs(d);u.p[i]=max(d,0);u.b[i]=max(-d,0);
        u.key=max(u.key,abs(d));
      }
      if(!ok || (sd-Q)%(2*Q) || sa>5*Q || (5*Q-sa)%2) continue;
      u.r=(5*Q-sa)/2;
      if(u.r<=7*(Q-1)-sa)rows.push_back(u);
    }
  }
  stable_sort(rows.begin(),rows.end(),[](auto &a,auto &b){return a.key<b.key;});
}
bool witness(const C& c,C& w){
  for(const auto &row:rows){
    Seven room;int sr=0,i=0;
    for(;i<7;i++){
      room[i]=min(c[i]-row.p[i],c[i+7]-row.b[i]);
      if(room[i]<0)break;
      sr+=room[i];
    }
    if(i!=7 || sr<row.r)continue;
    for(i=0;i<7;i++){w[i]=row.p[i];w[i+7]=row.b[i];}
    for(int k=0;k<row.r;k++){
      i=int(max_element(room.begin(),room.end())-room.begin());
      w[i]++;w[i+7]++;room[i]--;
    }
    Seven d;int Y=0;
    for(i=0;i<7;i++){
      if(w[i]>c[i] || w[i+7]>c[i+7])abort();
      d[i]=w[i]-w[i+7];Y+=w[i+7];
    }
    if(total(w)!=5*Q || Y%Q)abort();
    for(i=0;i<4;i++)if((Y+d[i]+d[4]+(i<2?d[6]:0))%Q)abort();
    return true;
  }
  return false;
}
void visit(C c){
  int slack=total(c)-threshold;
  if(slack<0 || timed) return;
  c=canon(c);
  if(!seen.insert(c).second)return;
  if((++visits%1024)==0 && chrono::steady_clock::now()>deadline){timed=true;return;}
  C w;
  if(!witness(c,w)){
    negative++;
    for(int i=0;i<14;i++)if(c[i]<Q-1){
      c[i]++;bool good=witness(c,w);c[i]--;
      if(!good)return;
    }
    ans.insert(c);return;
  }
  positive++;
  for(int i=0;i<14;i++)if(w[i] && c[i]-w[i]+1<=slack){
    int x=c[i];c[i]=w[i]-1;visit(c);c[i]=x;
  }
}
int main(){
  int n;cin>>n;set<C> parents;
  for(int j=0;j<n;j++){C c;for(auto &x:c)cin>>x;parents.insert(c);}
  auto endall=chrono::steady_clock::now()+chrono::seconds(191);
  for(Q=8;Q<=64;Q*=2){
    threshold=10*Q-13;visits=positive=negative=0;timed=false;
    ans.clear();seen.clear();make_rows();
    deadline=endall;
    for(C c:parents){for(auto &x:c)x=2*x+1;visit(c);if(timed)break;}
    cout<<"q="<<Q<<" rows="<<rows.size()<<" boxes="<<visits<<" fully_searched="<<!timed<<endl;
    if(timed)break;
    map<int,int> hist,nh;int maxLow=0,maxHighDef=0;
    for(const C&c:ans){
      hist[10*Q-total(c)]++;
      int high=0;
      for(int x:c){if(x>=Q/2){high++;maxHighDef=max(maxHighDef,Q-1-x);}
                    else maxLow=max(maxLow,x);}
      nh[high]++;
    }
    cout<<"maximal bad orbit counts (length deficit:number)";
    for(auto p:hist)cout<<" "<<p.first<<":"<<p.second;
    cout<<"\nhigh entries per orbit";
    for(auto p:nh)cout<<" "<<p.first<<":"<<p.second;
    cout<<" max low="<<maxLow<<" max high deficiency="<<maxHighDef<<endl;
    set<C> pred;
    for(C c:parents){
      for(auto &x:c)if(x>=Q/4)x+=Q/2;
      if(total(c)>=threshold)pred.insert(canon(c));
    }
    int shared=0;for(auto c:ans)shared+=pred.count(c);
    cout<<"stable-shape comparison predicted="<<pred.size()<<" actual="<<ans.size()<<" shared="<<shared<<endl;
    int printed=0;
    for(C c:ans)if(10*Q-total(c)==hist.begin()->first && printed++<4){
      cout<<"longest:";for(int x:c)cout<<" "<<x;cout<<endl;
    }
    parents=ans;
  }
}
'''
compiler=shutil.which("g++") or shutil.which("clang++")
if compiler:
    with tempfile.TemporaryDirectory() as td:
        p=pathlib.Path(td)
        (p/"cover.cpp").write_text(src)
        subprocess.run([compiler,"-std=c++17","-O3",str(p/"cover.cpp"),"-o",str(p/"cover")],check=True)
        data=str(len(parents))+"\n"+"\n".join(" ".join(map(str,c)) for c in parents)
        subprocess.run([str(p/"cover")],input=data,text=True,check=True)
else:
    print("no native compiler; exact q=4 base completed")
```
