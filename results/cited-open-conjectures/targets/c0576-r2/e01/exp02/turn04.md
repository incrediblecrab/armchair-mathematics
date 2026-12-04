```python
# Drop ALL orbit assumptions on the pair and plane heights. Search a
# necessary-condition relaxation, projecting away heights invisible to Q.
import itertools, os, shutil, subprocess, tempfile
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
struct Search {
 int n,a,N,U,m,k,base; vector<int>L,H,b,t,cap,first,chosen;
 vector<vector<int>> inc,through,meet;
 vector<int> opts,ub,deg;
 long long patterns=0,nodes=0,neg=0;
 bool stopped=false;
 chrono::steady_clock::time_point start;
 int C2(int x){return x*(x-1)/2;}
 int C3(int x){return x*(x-1)*(x-2)/6;}
 int line(int u,int z){return C3(u)+(z-u)*C2(u);}
 int plane(int j,int z){int s=C3(z);for(int i:inc[j])s-=line(b[i],z);return s;}
 bool timeup(){
  if(((nodes+patterns)&1023)==0 &&
     chrono::duration<double>(chrono::steady_clock::now()-start).count()>32)
    stopped=true;
  return stopped;
 }
 // Exact maximum integral packing of blocks above the empty/singleton flag.
 bool pack(int p){
  vector<vector<pair<int,int>>> at(N);
  auto add=[&](int S,int w){
   if(!w || (S&p)!=p)return;
   S^=p;
   at[__builtin_ctz(S)].push_back({S,w});
  };
  for(int i:chosen)add(L[i],b[i]);
  for(int j=0;j<k;j++)add(H[j],t[j]);
  vector<int> dp(U+1);
  for(int s=1;s<=U;s++){
   if(s&p)continue;
   int v=__builtin_ctz(s),w=dp[s^(1<<v)];
   for(auto [h,c]:at[v])if((s&h)==h)w=max(w,c+dp[s^h]);
   if(w>a)return false;
   dp[s]=w;
  }
  return true;
 }
 bool local(){
  for(int i=0;i<m;i++){
   // Unknown low pair heights are at most 1; lifting their bottom
   // height to 1 only weakens this sum-of-plane-excesses constraint.
   int z=max(1,b[i]),s=z;
   for(int j:through[i])s+=max(0,t[j]-z);
   if(s>a)return false;
  }
  for(int j=0;j<k;j++)for(int h=0;h<j;h++){
   int i=meet[j][h],u=i<0?0:max(1,b[i]);
   if(t[j]+t[h]>a+u)return false;
  }
  return true;
 }
 void planes(int s,int loss){
  nodes++;
  if(neg || timeup())return;
  if(loss>base){
   if(pack(0)){
    bool ok=true;for(int e=0;e<N && ok;e++)ok=pack(1<<e);
    if(ok){
     neg++;cout<<" SURVIVOR relaxed Q="<<base-loss<<" b(mask:value)";
     for(int i:chosen)cout<<" "<<L[i]<<":"<<b[i];
     cout<<" t(mask:value)";
     for(int j=0;j<k;j++)if(t[j])cout<<" "<<H[j]<<":"<<t[j];
     cout<<endl;return;
    }
   }
   return; // Increasing heights cannot repair a failed packing.
  }
  if(s==(int)opts.size() || loss+ub[s]<=base)return;
  int j=opts[s],lo=t[j],old=plane(j,lo);
  for(int u=cap[j];u>lo && !neg && !stopped;u--){
   int gain=plane(j,u)-old;if(gain<=0)continue;
   t[j]=u;if(local())planes(s+1,loss+gain);
  }
  t[j]=lo;
  if(!neg && !stopped)planes(s+1,loss);
 }
 bool setup(){
  patterns++;
  if(timeup())return false;
  int loss=0;for(int i:chosen)loss+=line(b[i],a-1);
  vector<int> op,ds;
  for(int j=0;j<k;j++){
   int lo=0,hi=a-1;
   vector<int> star(N);
   for(int i:chosen){
    if((L[i]&H[j])!=L[i]){hi=min(hi,a-b[i]);continue;}
    for(int e=0;e<N;e++)if(L[i]>>e&1)lo=max(lo,star[e]+=b[i]);
    for(int f:inc[j])if(!(L[f]&L[i]))lo=max(lo,b[i]+b[f]);
   }
   if(lo>hi)return false;
   t[j]=lo;cap[j]=hi;
   int old=plane(j,lo);loss+=old;
   // The plane loss is convex in its height (a cubic binomial minus
   // an affine function), so its maximum is at an endpoint.
   int g=plane(j,hi)-old;
   if(g>0){op.push_back(j);ds.push_back(g);}
  }
  if(!local())return false;
  int sum=0;for(int d:ds)sum+=d;
  if(loss+sum<=base)return true;
  if(!pack(0))return false;
  for(int e=0;e<N;e++)if(!pack(1<<e))return false;
  vector<pair<int,int>> sortop;
  for(int s=0;s<(int)op.size();s++)sortop.push_back({ds[s],op[s]});
  sort(sortop.rbegin(),sortop.rend());opts.clear();ub.assign(op.size()+1,0);
  for(auto [d,j]:sortop)opts.push_back(j);
  for(int s=(int)op.size()-1;s>=0;s--)ub[s]=ub[s+1]+sortop[s].first;
  planes(0,loss);return true;
 }
 void pairs(int last,int idx,int squares){
  // If a necessary upper constraint already fails at the minimum plane
  // heights, don't prune descendants: raising another bottom pair can help.
  setup();
  if(neg||stopped)return;
  for(int v=last;v>=2;v--){
   if(squares+v*v>a*a)continue;
   for(int i=(v==last?idx+1:0);i<m;i++){
    if(b[i] || (chosen.empty() && !first[i]))continue;
    if(!chosen.empty() && v+b[chosen[0]]>=a)continue;
    bool ok=true;for(int e=0;e<N;e++)if((L[i]>>e&1)&&deg[e]+v>a)ok=false;
    if(!ok)continue;
    b[i]=v;chosen.push_back(i);for(int e=0;e<N;e++)if(L[i]>>e&1)deg[e]+=v;
    pairs(v,i,squares+v*v);
    for(int e=0;e<N;e++)if(L[i]>>e&1)deg[e]-=v;
    chosen.pop_back();b[i]=0;if(neg||stopped)return;
   }
  }
 }
 void run(int ac){
  a=ac;base=C3(a-1);patterns=nodes=neg=0;stopped=false;
  start=chrono::steady_clock::now();pairs(a-1,-1,0);
  cout<<"a="<<a<<" heavy-pair patterns="<<patterns<<" plane nodes="<<nodes
      <<" status="<<(neg?"relaxed survivor":stopped?"timeout":"EXCLUDED")<<endl;
 }
 void init(){
  cin>>n;N=2*n;U=(1<<N)-1;cin>>m;L.resize(m);first.resize(m);
  for(int&i:L)cin>>i;for(int&i:first)cin>>i;
  cin>>k;H.resize(k);for(int&i:H)cin>>i;
  inc.resize(k);through.resize(m);meet.assign(k,vector<int>(k,-1));
  for(int j=0;j<k;j++)for(int i=0;i<m;i++)if((L[i]&H[j])==L[i]){
   inc[j].push_back(i);through[i].push_back(j);
   for(int h=0;h<j;h++)if((H[h]&H[j])==L[i])meet[j][h]=i;
  }
  b.assign(m,0);deg.assign(N,0);t.resize(k);cap.resize(k);
  for(int ac=3;ac<=8;ac++){run(ac);if(stopped || neg)break;}
 }
};
int main(){Search x;x.init();}
'''
# Big nef implies t_H<a: otherwise D is bounded above in effective
# order by a(alpha-x_H), nef of cube zero. Likewise two heavy pairs cannot
# sum to a: if coplanar their common plane has height >= their sum; if
# skew, b_i h_i+b_j h_j, h_i=alpha-sum_{F containing i}x_F (i a pair),
# is nef with cube zero at b_i+b_j=a and dominates D. The empty/singleton
# flags already imply their sum <=a. Mixed products of nef classes with
# effective boundary classes are nonnegative by applying the flag test.
with tempfile.TemporaryDirectory() as td:
    f=os.path.join(td,'ind.cpp'); exe=os.path.join(td,'ind')
    with open(f,'w') as w: w.write(src)
    subprocess.run([shutil.which('g++') or 'clang++','-std=c++17','-O3',f,'-o',exe],check=True)
    for n,E in [(4,[(0,1),(0,2),(0,3),(1,2),(1,3)]),
                (5,[(0,1),(0,2),(0,3),(1,2),(1,3),(3,4)]),
                (5,[e for e in itertools.combinations(range(5),2) if e!=(3,4)])]:
        L=[(1<<i)|(1<<j) for i,j in itertools.combinations(range(2*n),2)]
        H=[(3<<(2*i))|(3<<(2*j)) for i,j in E]
        H+= [s for q in itertools.combinations(range(2*n),3)
             if not any((s:=sum(1<<x for x in q))&h==s for h in H)]
        autos=[p for p in itertools.permutations(range(n))
               if all(tuple(sorted((p[i],p[j]))) in E for i,j in E)]
        def orbit(l):
            i,j=[x//2 for x in range(2*n) if l>>x&1]
            return min((3<<(2*p[i])) if i==j else
                       (1<<(2*p[i]))|(1<<(2*p[j])) for p in autos)
        first=[int(all(orbit(u)!=orbit(l) for u in L[:i])) for i,l in enumerate(L)]
        data=[n,len(L),*L,*first,len(H),*H]
        print("graph",n,E,"no symmetry assumption on heights",flush=True)
        subprocess.run([exe],input=' '.join(map(str,data)),text=True,check=True)
```
