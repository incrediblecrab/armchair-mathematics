```python
import itertools as I, time, subprocess, shutil
import numpy as np
from collections import Counter

U=np.uint64
def orbit(a,n):
    N=1<<n
    v=np.array([a,a^((1<<N)-1)],dtype=U)
    for i in range(n):
        low=U(sum(1<<x for x in range(N) if not (x>>i)&1))
        h=U(1<<i)
        u=np.concatenate((v,((v&low)<<h)|((v>>h)&low)))
        parts=[u]
        for j in range(i):
            m=U(sum(1<<x for x in range(N) if (x>>j)&1 and not (x>>i)&1))
            t=U((1<<i)-(1<<j))
            z=(u^(u>>t))&m
            parts.append(u^z^(z<<t))
        v=np.unique(np.concatenate(parts))
    return v

def keys(v,n):
    key=np.zeros(len(v),dtype=np.int64)
    for tri in I.combinations(range(n),3):
        diff=np.zeros(len(v),dtype=np.int64)
        for k in range(4):
            for J in I.combinations(tri,k):
                x=sum(1<<j for j in J)
                diff+=(-1)**(3-k)*((v>>U(x))&U(1)).astype(np.int64)
        key=9*key+4+diff
    return key

cat=[[0]]
tabs=np.array([0,1],dtype=U)
for n in range(1,7):
    N=1<<(n-1)
    prev=np.array(cat[-1],dtype=U)
    kk=keys(tabs,n-1); p=np.argsort(kk); kk,tt=kk[p],tabs[p]
    seen,reps,chunks=set(),[],[]
    for u,k in zip(prev.tolist(),keys(prev,n-1)):
        lo,hi=np.searchsorted(kk,k),np.searchsorted(kk,k,side="right")
        for v in tt[lo:hi].tolist():
            a=u|(v<<N)
            if a in seen: continue
            o=orbit(a,n)
            reps.append(int(o[0]))
            seen.update(o[np.isin(o&U((1<<N)-1),prev)].tolist())
            if n<6: chunks.append(o)
    if n<6: tabs=np.concatenate(chunks)
    cat.append(sorted(reps))
assert list(map(len,cat[1:]))==[2,4,14,58,256,578]

def bits(a,n):
    return np.unpackbits(np.frombuffer(a.to_bytes(((1<<n)+7)//8,'little'),dtype=np.uint8),
                         bitorder='little')[:1<<n]
def mask(v): return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')
def norm(a,n): return min(a,a^((1<<(1<<n))-1))
raw=[set() for _ in range(12)]
for n in (3,5,7,9,11):
    raw[n].add(norm(sum(1<<x for x in range(1<<n) if 2*x.bit_count()>n),n))
groups=(3,3,1,1,3)
def opp(k):return tuple(v-i for v,i in zip(groups,k))
half=[k for k in I.product(*(range(v+1) for v in groups)) if k<opp(k)]
for h in ('eee6eee0e8808880dff0d0094000d000','ffecfeecc880c080fdb0808108008001'):
    m=int(h,16)
    b={k:(m>>j)&1 for j,k in enumerate(half)}
    b.update({opp(k):1-v for k,v in list(b.items())})
    def key(x):
        k=[]
        for v in groups: k.append((x%2**v).bit_count()); x>>=v
        return tuple(k)
    a=sum(b[key(x)]<<x for x in range(2048))
    raw[11].add(norm(a,11))
for n in range(11,2,-1):
    for a in raw[n]:
        v=bits(a,n)
        for i in range(n):
            pair=v.reshape(-1,2,1<<i)
            for b in (0,1):raw[n-1].add(norm(mask(pair[:,b,:].ravel()),n-1))

G=[]; counts=Counter()
for n in range(2,12):
    catn=set(cat[n]) if n<=6 else set()
    for a in sorted(raw[n]|catn):
        w=1-2*bits(a,n).astype(np.int32)
        for i in range(n):
            t=w.reshape(-1,2,1<<i)
            l,h=t[:,0,:].copy(),t[:,1,:].copy()
            t[:,0,:],t[:,1,:]=l+h,l-h
        supp=np.flatnonzero(w).tolist()
        if np.bitwise_or.reduce(supp)!=(1<<n)-1:continue
        d=max(x.bit_count() for x in supp)
        if d<=3 and n<=6 and a not in catn:continue
        counts[n,d]+=1
        G.append(f"{n} {d} {hex(a)} "+' '.join(map(str,w.tolist())))
print("gate counts",sorted(counts.items()),flush=True)
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using ll=long long;
constexpr int Q=1024;
int pc(int s){return __builtin_popcount(s);}
int bit(int s){return __builtin_ctz(s);}
struct State{int d,m,w;};
struct Gate{
 int n,N,r; string mask; vector<int> w,cover,top; vector<vector<int>> inc;
 void read(){
  cin>>n>>r>>mask; N=1<<n; w.resize(N);cover.resize(N);inc.resize(n);
  for(int s=0;s<N;s++){cin>>w[s];cover[s]=(w[s]!=0);}
  for(int s=N-1;s;s--)if(cover[s])for(int j=s;j;j&=j-1)cover[s^(j&-j)]=1;
  for(int s=1;s<N;s++)if(cover[s]){
   bool mx=true;
   for(int j=(N-1)^s;j;j&=j-1)if(cover[s|(j&-j)]){mx=false;break;}
   if(mx){for(int j=s;j;j&=j-1)inc[bit(j)].push_back(top.size());top.push_back(s);}
  }
 }
};
struct Row{int pred,i,c,len; array<pair<int,int>,11> der;};
vector<Gate> gates;
vector<State> incState[12];
map<pair<int,int>,string> how;
map<int,int> pool,pts;
map<int,string> source;
int D;
ll countLeaf,totalLeaf;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
struct Search{
 Gate& g; vector<vector<Row>> cache; vector<int> load; array<State,11> ch;
 Search(Gate& gate):g(gate),cache(g.N){for(int s:g.top)load.push_back(pc(s));}
 string record(ll f){
  ostringstream o;o<<g.n<<" "<<g.mask<<" outputSign "<<(f<0?-1:1)<<" children";
  for(int i=0;i<g.n;i++)o<<" ("<<ch[i].d<<","<<ch[i].m<<","<<ch[i].w<<")";
  return o.str();
 }
 void leaf(int H){
  ++countLeaf;
  if((countLeaf&262143)==0 && sec()>245){cout<<"TIME D "<<D<<" evaluated "<<countLeaf<<endl;exit(0);}
  auto &rows=cache[H];
  if(rows.empty()){
   int id[2048];
   for(int t=0;;t=(t-H)&H){
    if(g.cover[t]){
     int i=t?bit(t):0;
     Row row{t?id[t^(1<<i)]:0,i,g.w[t],0,{}};
     for(int j=(g.N-1)^t;j;j&=j-1){
      int u=bit(j),c=g.w[t|(1<<u)]; if(c)row.der[row.len++]={u,c};
     }
     id[t]=rows.size();rows.push_back(row);
    }
    if(t==H)break;
   }
  }
  ll f=0,df[11]={},p[2048];
  for(int k=0;k<(int)rows.size();k++){
   const auto &r=rows[k];
   p[k]=k?p[r.pred]*ch[r.i].m/Q:Q;
   f+=p[k]*r.c;
   for(int j=0;j<r.len;j++){auto [i,c]=r.der[j];df[i]+=p[k]*c;}
  }
  ll w=0;for(int i=0;i<g.n;i++)w+=llabs(df[i])*ch[i].w;
  assert(f%g.N==0 && w%(g.N*Q)==0);
  int M=llabs(f)/g.N,W=w/(g.N*Q);
  auto it=pts.find(M);
  if(it==pts.end() || W>it->second){
   pts[M]=pts[-M]=W;source[M]=record(f);
   if(ll(M+W)*(M+W)>ll(D|1)*Q*Q){
    cout<<"CROSSING "<<D<<" "<<M<<" "<<W<<" "<<source[M]<<endl;
    for(const auto &[k,v]:how)cout<<"child "<<k.first<<" "<<k.second<<" "<<v<<endl;
    exit(0);
   }
  }
 }
 void walk(int i,int H,int mx){
  if(i==g.n){if(mx==D)leaf(H);return;}
  auto &ix=g.inc[i];int local=0;
  for(int j:ix)local=max(local,load[j]);
  for(int d=1;d<=min(D-1,1+D-local);d++){
   if(incState[d].empty())continue;
   if(d>1)for(int j:ix)load[j]+=d-1;
   for(auto s:incState[d]){
    ch[i]=s;walk(i+1,H|(s.m!=0?1<<i:0),max(mx,local+d-1));
   }
   if(d>1)for(int j:ix)load[j]-=d-1;
  }
 }
};
int main(){
 int K;cin>>K;gates.resize(K);for(auto &g:gates)g.read();
 incState[1].push_back({1,0,Q});pool={{-Q,0},{0,Q},{Q,0}};
 for(D=2;D<=11;D++){
  countLeaf=0;pts=pool;source.clear();
  for(auto &g:gates)if(g.r<=D){Search s(g);s.walk(0,0,g.r);}
  vector<pair<int,int>> H;
  for(auto [x,y]:pts){
   while(H.size()>=2){
    auto [a,b]=H[H.size()-2];auto [c,d]=H.back();
    if(ll(d-b)*(x-c)>ll(y-d)*(c-a))break;
    H.pop_back();
   }
   H.push_back({x,y});
  }
  int best=0;
  cout<<"D "<<D<<" leaves "<<countLeaf<<" hull at scale "<<Q<<" (nonnegative side):";
  for(auto [x,y]:H){
   if(x>=0)cout<<" ("<<x<<","<<y<<")";
   best=max(best,abs(x)+y);
   if(!pool.count(x)||y>pool[x]){
    incState[D].push_back({D,x,y});how[{D,abs(x)}]=source.at(abs(x));
   }
  }
  pool.clear();pool.insert(H.begin(),H.end());
  cout<<" best "<<best<<" elapsed "<<sec()<<endl;
 }
}
'''
compiler=shutil.which("g++") or shutil.which("clang++")
assert compiler,"no C++ compiler"
subprocess.run([compiler,"-std=c++17","-O3","-x","c++","-","-o","./mixed_tree_search"],
               input=cpp,text=True,check=True)
subprocess.run(["./mixed_tree_search"],input=str(len(G))+'\n'+'\n'.join(G),text=True,check=True)
```
