```python
from pathlib import Path
import tempfile, subprocess, time
wd = Path(tempfile.mkdtemp(prefix="p4link-", dir=".")).resolve()
print("work directory:", wd, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
int r,l,id[17][17],ep[136],cx[136],var[136],byvar[31],coreid[21];
vector<int> P, starts;
vector<pair<int,int>> sorts; // (unused here; sorting is encoded below)
U base[17],full;
int fixededges,best,donecores;
U winner,winB;
long long visits;
struct Core {U present;int cost;};
vector<Core> cores;
struct Sub {U Q,V;int a,f[4];};
vector<Sub> subs;
void init(int R,vector<int> parts){
 r=R;l=13-r;P=parts;int n=0;fill(base,base+17,0);starts.clear();
 auto ed=[](int a,int b){base[a]|=1u<<b;base[b]|=1u<<a;};
 for(int h:P){starts.push_back(n);for(int j=1;j<abs(h);j++)ed(n,n+j);
 if(h==-3)ed(n+1,n+2);n+=abs(h);}
 assert(n==l);
 for(int i=l;i<l+4;i++){for(int j=0;j<i;j++)ed(i,j);}
 fixededges=0;int t=0,k=0;
 for(int i=0;i<17;i++)for(int j=i+1;j<17;j++){
  id[i][j]=id[j][i]=t;ep[t]=(1u<<i)|(1u<<j);cx[t]=var[t]=-1;
  if((base[i]>>j)&1)fixededges++;
  if(i>=l && j>=l+4){cx[t]=k;coreid[k++]=t;}
  if(i<l && j>=l+4){int v=r*i+j-l-4;var[t]=v;byvar[v]=t;}
  ++t;
 }
 full=(1u<<(r*l))-1;
 cores.clear();set<U> seen;
 for(U b=0;b<(1u<<k);b++){
  int c[4]={},x[3]={};U z=0;
  for(int j=0;j<k;j++)if((b>>j)&1){
   int a=lb(ep[coreid[j]]),d=lb(ep[coreid[j]]&(ep[coreid[j]]-1));
   if(a<l+4){c[a-l]|=1<<(d-l-4);x[d-l-4]++;}
   else z|=1u<<((a-l-4)*3+d-l-4);
  }
  if(!is_sorted(c,c+4)||c[3]==(1<<r)-1||*max_element(x,x+r)==4)continue;
  int pi[3]={0,1,2};U canon=~0u;
  do{
   int w[4]={};U key=0;
   for(int a=0;a<4;a++)for(int i=0;i<r;i++)if(c[a]>>i&1)w[a]|=1<<pi[i];
   sort(w,w+4);
   for(int a=0;a<4;a++)key=(key<<r)|w[a];
   key<<=9;
   for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)if(z>>(3*i+j)&1)
     key|=1u<<(3*min(pi[i],pi[j])+max(pi[i],pi[j]));
   canon=min(canon,key);
  }while(next_permutation(pi,pi+r));
  if(seen.insert(canon).second)cores.push_back({b,pc(b)});
 }
 assert(cores.size()==(r==2?16:278));
 stable_sort(cores.begin(),cores.end(),[](Core a,Core b){return a.cost>b.cost;});
 subs.clear();
 for(U S=255;S<(1u<<17);){
  Sub s{};for(U aa=S;aa;aa&=aa-1){int i=lb(aa);
    for(U bb=aa&(aa-1);bb;bb&=bb-1){int j=lb(bb),e=id[i][j];
     if(var[e]>=0)s.V|=1u<<var[e];
     else if(cx[e]>=0)s.Q|=1u<<cx[e];
     else if(!(base[i]>>j&1)){if(s.a<4)s.f[s.a]=e;s.a++;}
    }}
  if(s.a<=4)subs.push_back(s);
  U a=S&-S,b=S+a;S=(((b^S)>>2)/a)|b;
 }
}
struct Hash {
 size_t operator()(uint64_t x)const{x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
};
struct Node{int v,a,b,need;};
vector<Node> nd;
unordered_map<uint64_t,int,Hash> uniq,oc;
int node(int v,int a,int b){
 if(a==b)return a;
 assert(a<(1<<28)&&b<(1<<28));
 uint64_t k=(uint64_t(v)<<56)|(uint64_t(a)<<28)|b;
 auto [it,ok]=uniq.emplace(k,nd.size());
 if(ok)nd.push_back({v,a,b,min(nd[a].need,1+nd[b].need)});
 return it->second;
}
int Or(int a,int b){
 if(a==1||b==1)return 1;if(!a||a==b)return b;if(!b)return a;
 if(a>b)swap(a,b);uint64_t k=(uint64_t(a)<<32)|b;
 auto it=oc.find(k);if(it!=oc.end())return it->second;
 Node x=nd[a],y=nd[b];int v=min(x.v,y.v);
 int lo=Or(x.v==v?x.a:a,y.v==v?y.a:b),hi=Or(x.v==v?x.b:a,y.v==v?y.b:b);
 int res=node(v,lo,hi);oc.emplace(k,res);return res;
}
int term(U ones,U zeros=0){
 int a=1;for(U s=ones|zeros;s;){int v=31-__builtin_clz(s);s^=1u<<v;
 a=(ones>>v&1)?node(v,0,a):node(v,a,0);}return a;
}
int ant(const vector<U>&m,int cost){
 vector<U> q;
 for(U a:m)if(pc(a)<=cost)q.push_back(a);
 sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());
 if(!q.empty()&&!q[0])return 1;
 int a=0;for(U t:q)a=Or(a,term(t));return a;
}
vector<U> rules[137]; // 136 is original target presence
void add(vector<U>&a,U m){if(m==0){a.assign(1,0);return;}if(a.empty()||a[0])a.push_back(m);}
bool legal(int f[],int k){
 if(k<3)return true;U a=ep[f[0]],b=ep[f[1]],c=ep[f[2]];
 return pc(a|b|c)==4 && !(a&b&c);
}
void allow(int color,U V,U todo,int f[],int k,int cap){
 if(k==3){if(legal(f,3)&&pc(V)<=cap)add(rules[color],V);return;}
 if(pc(V)-(3-k)>cap)return;
 if(pc(V)<=cap)add(rules[color],V);
 for(;todo;todo&=todo-1){
  int i=lb(todo);f[k]=byvar[i];
  allow(color,V^(1u<<i),todo&(todo-1),f,k+1,cap);
 }
}
struct State{int n=0,p=0,x[195],w[195];};
int cap,baseE;U B;
void dfs(const State&st,int num,int gain,U chosen,int freebits){
 ++visits;
 State t;int v=32,slack=cap-num,upper=gain;
 for(int j=0;j<st.n;j++){
  int a=st.x[j],w=st.w[j];
  if(a==1){if(!w)return;gain+=w;continue;}
  if(!a||nd[a].need>slack)continue;
  t.x[t.n]=a;t.w[t.n++]=w;v=min(v,nd[a].v);
  upper+=w;
 }
 // upper didn't include the rules that became certain in this call.
 upper=gain;for(int j=0;j<t.n;j++)upper+=t.w[j];
 if(baseE+cap+upper<=best)return;
 if(!t.n||slack==0){
  if(slack==0)for(int j=0;j<t.n;j++){
   int a=t.x[j];while(a>1)a=nd[a].a;
   if(a){if(!t.w[j])return;gain+=t.w[j];}
  }
  int e=num;U D=chosen;
  if(!t.n){U avail=full&~((1u<<freebits)-1);
   // Bits skipped before freebits were explicitly tracked as still available
   // in the wrapper below, not here. See dfs2 instead.
   (void)avail;}
  return;
 }
}
// undecided bits include bits skipped by the reduced diagram; they may be
// filled to budget at a terminal since they cannot affect any remaining test.
void dfs2(const State&st,int num,int gain,U chosen,U undec){
 ++visits;
 State t;int v=32,slack=cap-num,ng=0;
 for(int j=0;j<st.n;j++){
  int a=st.x[j],w=st.w[j];
  if(a==1){if(!w)return;gain+=w;continue;}
  if(!a||nd[a].need>slack)continue;
  t.x[t.n]=a;t.w[t.n++]=w;v=min(v,nd[a].v);ng+=w;
 }
 int maxE=baseE+num+min(slack,pc(undec));
 if(maxE+gain+ng<=best)return;
 if(!t.n||slack==0){
  for(int j=0;j<t.n;j++){int a=t.x[j];while(a>1)a=nd[a].a;
   if(a){if(!t.w[j])return;gain+=t.w[j];}}
  if(maxE+gain>best){
   best=maxE+gain;winner=chosen;winB=B;
   for(int j=maxE-baseE-num;j--;undec&=undec-1)winner|=undec&-undec;
  }return;
 }
 U bit=1u<<v;assert(undec&bit);undec^=bit;
 State a=t,b=t;
 for(int j=0;j<t.n;j++){Node n=nd[t.x[j]];if(n.v==v){a.x[j]=n.a;b.x[j]=n.b;}}
 dfs2(b,num+1,gain,chosen|bit,undec);
 dfs2(a,num,gain,chosen,undec);
}
// Indicator that the first bit string is lexicographically greater than the second.
int wrong(int i,int j,int len){
 int out=0;
 for(int k=0;k<len;k++){
  int v=i+k,w=j+k;int x=term(1u<<v,1u<<w);
  int same0=term(0,(1u<<v)|(1u<<w)),same1=term((1u<<v)|(1u<<w));
  // OR-of-terms for the first difference; construct the entire comparator
  // directly by enumerating the left string below instead.
  (void)x;(void)same0;(void)same1;
 }
 for(int a=1;a<(1<<len);a++){
  int tail=0;
  for(int k=len-1;k>=0;k--){
   if(a>>k&1)tail=node(j+k,1,tail);else tail=node(j+k,tail,0);
  }
  for(int k=len-1;k>=0;k--)tail=(a>>k&1)?node(i+k,0,tail):node(i+k,tail,0);
  out=Or(out,tail);
 }return out;
}
void solve(Core core){
 B=core.present;baseE=fixededges+core.cost;cap=65-baseE;if(cap<0)return;
 for(auto&a:rules)a.clear();
 for(const auto&s:subs){
  U mis=s.Q&~B;int nf=s.a+pc(mis);if(nf>4)continue;
  int f[5];copy(s.f,s.f+s.a,f);int z=s.a;
  for(;mis;mis&=mis-1)f[z++]=coreid[lb(mis)];
  int ff[4];
  if(nf<=3){copy(f,f+nf,ff);allow(136,s.V,s.V,ff,nf,cap+1);}
  for(int j=0;j<nf;j++){
   int c=f[j];if(!rules[c].empty()&&!rules[c][0])continue;
   int t=0;for(int i=0;i<nf;i++)if(i!=j)ff[t++]=f[i];
   allow(c,s.V,s.V,ff,t,cap);
  }
 }
 if(!rules[136].empty()&&!rules[136][0])return;
 // If M witnesses target presence, setting any missing bit of M supplies a
 // repair exactly when all the other bits of M are present.
 sort(rules[136].begin(),rules[136].end());
 rules[136].erase(unique(rules[136].begin(),rules[136].end()),rules[136].end());
 for(U m:rules[136])for(U v=m;v;v&=v-1)add(rules[byvar[lb(v)]],m^(v&-v));
 int possible=0;for(int i=0;i<136;i++)possible+=!rules[i].empty();
 if(65+possible<=best)return;
 nd={{32,0,0,100},{32,1,1,0}};uniq.clear();oc.clear();
 State st;map<int,int> weights;
 int forbid=ant(rules[136],cap);
 if(P.size()==1){for(int i=0;i<l;i++)if(pc(base[i])==4+l-1)
   forbid=Or(forbid,term(((1u<<r)-1)<<(r*i)));}
 if(forbid==1)return;
 auto no=[&](int a){if(a){st.x[st.n]=a;st.w[st.n++]=0;}};
 no(forbid);
 for(int i=0;i<136;i++)if(!rules[i].empty())weights[ant(rules[i],cap)]++;
 int gain=weights[1];weights.erase(0);weights.erase(1);
 int ub=gain;for(auto [a,w]:weights)ub+=w;
 if(65+ub<=best)return;
 // If no conditional repairs/target restrictions remain no symmetry breaking is needed.
 if(!weights.empty()||forbid){
  for(int j=0;j<(int)P.size();j++){
   int h=P[j],n=abs(h),i=starts[j],leaf=(h==2||h==-3)?0:1;
   for(int k=leaf;k+1<n;k++)no(wrong((i+k)*r,(i+k+1)*r,r));
   if(j && P[j-1]==h && n*r<=10)no(wrong((i-n)*r,i*r,n*r));
  }
 }
 for(auto [a,w]:weights){st.x[st.n]=a;st.w[st.n++]=w;}
 dfs2(st,0,gain,0,full);
}
vector<vector<int>> all;
void gen(int rem,const vector<int>&H,int pos,vector<int>&p){
 if(!rem)all.push_back(p);
 for(int i=pos;i<(int)H.size();i++)if(abs(H[i])<=rem){p.push_back(H[i]);
 gen(rem-abs(H[i]),H,i,p);p.pop_back();}
}
int main(int argc,char**argv){
 int R=atoi(argv[1]);vector<int> h={1,2,3,-3},p;
 if(R==2)for(int i=4;i<=11;i++)h.push_back(i);
 gen(13-R,h,0,p);
 for(int t=argc>2?atoi(argv[2]):0;t<(int)all.size()&&(argc<=3||t<atoi(argv[3]));t++){
  auto start=chrono::steady_clock::now();init(R,all[t]);best=-1;visits=0;
  for(auto c:cores)solve(c);
  printf("%d %d :",R,t);for(int x:P)printf(" %d",x);
  printf(" | %d %u %u %lld %.3f\n",136-best,winB,winner,visits,
   chrono::duration<double>(chrono::steady_clock::now()-start).count());fflush(stdout);
 }
}
'''
(wd/"s.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17",str(wd/"s.cpp"),"-o",str(wd/"s")],check=True)
start=time.monotonic()
for r,limit in [(2,115),(3,135)]:
    path=wd/f"results{r}"
    with path.open("w") as f:
        try:
            subprocess.run([str(wd/"s"),str(r)],stdout=f,check=True,timeout=limit)
        except subprocess.TimeoutExpired:
            pass
    lines=path.read_text().splitlines()
    print("r, completed types:",r,len(lines),flush=True)
    for line in (lines if len(lines)<=10 else lines[:3]+lines[-4:]):
        print(line,flush=True)
print("elapsed", round(time.monotonic()-start,1))
```
