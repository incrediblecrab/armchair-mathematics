```python
from itertools import combinations, permutations, product
import os, shutil, subprocess, tempfile

# First check the three actual survivors, not just nearby points.
# Above singleton p the three height-3 planes become the edges of a
# triangle. The height-2 plane is disjoint from that triangle above p.
for p, h, triangle in [(5, 51, [104,168,224]),
                       (5, 51, [416,672,800]),
                       (7,195, [416,672,896])]:
    P = 1 << p
    weights = [(h,2)] + [(s,1) for s in triangle]
    assert all(s & P for s,w in weights)
    load = [sum(w for s,w in weights if (s^P) >> e & 1) for e in range(10)]
    assert max(load) == 2
    print("singleton",p,"twice required mass",2*2+3*3,
          "> twice available mass",10,"loads",load,flush=True)

# Exhaustive a=5 follow-up with independent heights. Use exact fractional
# packing for the empty and singleton flags. Propagate any small pair
# heights FORCED by a pair->E interval, then recheck plane lower bounds.
src = r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using Z=long long;
using Mask=unsigned long long;
const int a=5;
int C2(int x){return x*(x-1)/2;}
int C3(int x){return x*(x-1)*(x-2)/6;}
int line(int x,int y){return C3(x)+(y-x)*C2(x);}
struct Search{
 int N,m,k,group;
 vector<int>L,H,b,t,cap,op,ub;
 vector<vector<int>> inc,th,meet,perm;
 vector<int> lm;
 long long patterns=0,nodes=0,tests=0,zerovol=0;
 bool stop=false,found=false;
 chrono::steady_clock::time_point start;
 bool expired(){
  if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>72)
   stop=true;
  return stop;
 }
 int pl(int j,int z,const vector<int>& bb){
  int w=C3(z);for(int i:inc[j])w-=line(bb[i],z);return w;
 }
 int lower(int j,const vector<int>& bb){
  int st[10]={},lo=0;
  for(int i:inc[j])if(bb[i]){
   int s=L[i];while(s){int e=__builtin_ctz(s);s&=s-1;lo=max(lo,st[e]+=bb[i]);}
   for(int f:inc[j])if(!(L[f]&L[i]))lo=max(lo,bb[i]+bb[f]);
  }
  return lo;
 }
 // max sum w_F lambda_F with nonnegative lambda and atom loads <=1.
 // Fraction-free simplex; a violated objective is an exact dual witness.
 bool pack(int P,const vector<int>& bb,const vector<int>& tt){
  int S[180],W[180],v=0;
  auto add=[&](int s,int w){if(w && (s&P)==P){S[v]=s^P;W[v++]=w;}};
  for(int i=0;i<m;i++)add(L[i],bb[i]);
  for(int j=0;j<k;j++)add(H[j],tt[j]);
  if(!v)return true;
  int rhs=v+N,bas[10];Z A[11][180],den=1;
  for(int i=0;i<=N;i++)fill(A[i],A[i]+rhs+1,0);
  for(int j=0;j<v;j++){
   A[N][j]=-W[j];
   for(int s=S[j];s;s&=s-1)A[__builtin_ctz(s)][j]=1;
  }
  for(int i=0;i<N;i++){bas[i]=v+i;A[i][v+i]=A[i][rhs]=1;}
  while(A[N][rhs]<=a*den){
   int e=0;while(e<rhs && A[N][e]>=0)e++;
   if(e==rhs)return true;
   int r=-1;
   for(int i=0;i<N;i++)if(A[i][e]>0){
    if(r<0){r=i;continue;}
    Z u=A[i][rhs]*A[r][e],w=A[r][rhs]*A[i][e];
    if(u<w || (u==w && bas[i]<bas[r]))r=i;
   }
   assert(r>=0);
   Z d=A[r][e];
   for(int i=0;i<=N;i++)if(i!=r){
    Z x=A[i][e];
    if(!x && d==den)continue;
    for(int j=0;j<=rhs;j++)A[i][j]=(d*A[i][j]-x*A[r][j])/den;
   }
   den=d;bas[r]=e;
  }
  return false;
 }
 bool packs(const vector<int>& bb,const vector<int>& tt){
  if(!pack(0,bb,tt))return false;
  for(int e=0;e<N;e++)if(!pack(1<<e,bb,tt))return false;
  return true;
 }
 int limit(int j){
  int u=cap[j];
  for(int h=0;h<k;h++)if(h!=j && t[h]){
   int i=meet[j][h];u=min(u,a+(i<0?0:max(1,b[i]))-t[h]);
  }
  for(int i:inc[j]){
   int z=max(1,b[i]),s=0;
   for(int h:th[i])if(h!=j)s+=max(0,t[h]-z);
   u=min(u,a-s);
  }
  return u;
 }
 void check(){
  tests++;
  vector<int> bb=b,tt=t;
  for(;;){
   bool change=false;
   for(int i=0;i<m;i++){
    int z=bb[i],s=z;for(int j:th[i])s+=max(0,tt[j]-z);
    if(s>a){
     if(z)return; // All unspecified pairs are bounded above by 1.
     bb[i]=1;change=true;
    }
   }
   for(int j=0;j<k;j++){
    int lo=lower(j,bb);if(lo>cap[j])return;
    if(lo>tt[j]){tt[j]=lo;change=true;}
   }
   if(!change)break;
  }
  if(!packs(bb,tt))return;
  int q=C3(a-1),V=a*a*a;
  for(int z:bb){q-=line(z,a-1);V-=3*a*z*z-2*z*z*z;}
  for(int j=0;j<k;j++){
   int u=tt[j];q-=pl(j,u,bb);V-=u*u*u;
   for(int i:inc[j]){int z=bb[i];V+=3*u*z*z-2*z*z*z;}
  }
  // These closed heights satisfy all flag intervals: inside a 3/4-atom
  // plane a fractional matching is bounded by the largest star sum or
  // disjoint-pair sum (the only nonintegral block can be a triangle).
  // Above a pair the covering planes partition the complement.
  assert(V>=0 && q<0);
  if(!V){zerovol++;return;}
  cout<<"EXACT CANDIDATE a,Q,V "<<a<<" "<<q<<" "<<V<<" pair masks:";
  for(int i=0;i<m;i++)if(bb[i])cout<<" "<<L[i]<<":"<<bb[i];
  cout<<" plane masks:";for(int j=0;j<k;j++)if(tt[j])cout<<" "<<H[j]<<":"<<tt[j];
  cout<<endl;found=true;
 }
 void dfs(int pos,int q){
  nodes++;if(found||stop || ((nodes&2047)==0 && expired()))return;
  if(q<0){check();return;}
  for(int s=pos;s<(int)op.size() && ub[s]>q;s++){
   int j=op[s],old=t[j],p0=pl(j,old,b),u=limit(j);
   for(int z=u;z>old;z--){
    int g=pl(j,z,b)-p0;if(g<=0)continue;
    t[j]=z;dfs(s+1,q-g);t[j]=old;if(found||stop)return;
   }
  }
 }
 // Return false only on obstructions that survive ADDING further heavy
 // pairs. This permits hereditary pruning in the outer enumeration.
 bool run(){
  patterns++;
  t.assign(k,0);cap.assign(k,a-1);
  int q=C3(a-1),stars[10]={},squares=0;
  for(int i=0;i<m;i++)if(b[i]){
   q-=line(b[i],a-1);squares+=b[i]*b[i];
   for(int s=L[i];s;s&=s-1)if((stars[__builtin_ctz(s)]+=b[i])>a)return false;
  }
  if(squares>a*a)return false;
  for(int j=0;j<k;j++){
   for(int i=0;i<m;i++)if((L[i]&H[j])!=L[i])cap[j]=min(cap[j],a-b[i]);
   t[j]=lower(j,b);if(t[j]>cap[j])return false;
   q-=pl(j,t[j],b);
  }
  if(!packs(b,t))return false;
  vector<pair<int,int>> o;
  for(int j=0;j<k;j++){
   int u=limit(j);if(u<t[j])return true;
   int g=pl(j,u,b)-pl(j,t[j],b);
   if(g>0)o.push_back({g,j});
  }
  sort(o.rbegin(),o.rend());op.clear();ub.assign(o.size()+1,0);
  for(auto [g,j]:o)op.push_back(j);
  for(int s=(int)o.size()-1;s>=0;s--)ub[s]=ub[s+1]+o[s].first;
  dfs(0,q);return true;
 }
 void solve(){
  cin>>N>>m;L.resize(m);lm.assign(1<<N,-1);
  for(int i=0;i<m;i++){cin>>L[i];lm[L[i]]=i;}
  cin>>k;H.resize(k);for(int& h:H)cin>>h;
  cin>>group;perm.assign(group,vector<int>(m));for(auto& p:perm)for(int& i:p)cin>>i;
  inc.resize(k);th.resize(m);meet.assign(k,vector<int>(k,-1));
  for(int j=0;j<k;j++){
   for(int h=0;h<k;h++)meet[j][h]=lm[H[h]&H[j]];
   for(int i=0;i<m;i++)if((H[j]&L[i])==L[i]){inc[j].push_back(i);th[i].push_back(j);}
  }
  start=chrono::steady_clock::now();b.assign(m,0);
  vector<int> marks(m);
  for(int i=0;i<m;i++)if(!marks[i]){
   for(auto& p:perm)marks[p[i]]=1;
   for(int z=3;z<=4;z++){b[i]=z;run();b[i]=0;if(found)return;}
  }
  // Distinct pairs sum to <a for a big nef class: at equality the nef
  // sum b_i h_i + b_j h_j, h_i=alpha-sum_{F>=i}x_F, dominates D and
  // has cube zero (h_i^2=h_j^2=0). So all other heavy patterns are 2s.
  vector<Mask> layer{0};
  for(int d=0;d<=6 && !layer.empty();d++){
   unordered_set<Mask> seen;vector<Mask> next;
   for(Mask B:layer){
    if(expired() || found)break;
    for(int i=0;i<m;i++)b[i]=(B>>i&1)?2:0;
    if(!run() || d==6 || found || stop)continue;
    for(int i=0;i<m;i++)if(!b[i]){
     Mask T=B|(1ULL<<i);if(seen.count(T))continue;
     next.push_back(T);
     for(auto& p:perm){
      Mask z=0;for(Mask s=T;s;s&=s-1)z|=1ULL<<p[__builtin_ctzll(s)];
      seen.insert(z);
     }
    }
   }
   if(stop||found)break;
   layer.swap(next);
  }
  cout<<"a=5 status="<<(found?"CANDIDATE":stop?"INCOMPLETE":"EXCLUDED")
      <<" heavy patterns="<<patterns<<" plane nodes="<<nodes
      <<" projected negative nodes="<<tests<<" feasible zero-volume closures="<<zerovol<<endl;
 }
};
int main(){Search x;x.solve();}
'''
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,'exact.cpp')
    exe=os.path.join(td,'exact')
    with open(path,'w') as f: f.write(src)
    subprocess.run([shutil.which('g++') or 'clang++','-std=c++17','-O3',path,'-o',exe],check=True)
    for n,E in [(4,[(0,1),(0,2),(0,3),(1,2),(1,3)]),
                (5,[(0,1),(0,2),(0,3),(1,2),(1,3),(3,4)]),
                (5,[e for e in combinations(range(5),2) if e!=(3,4)])]:
        L=[(1<<i)|(1<<j) for i,j in combinations(range(2*n),2)]
        H=[(3<<(2*i))|(3<<(2*j)) for i,j in E]
        H += [s for q in combinations(range(2*n),3)
              if not any((s:=sum(1<<x for x in q))&h==s for h in H)]
        autos=[]
        for p in permutations(range(n)):
            if not all(tuple(sorted((p[i],p[j]))) in E for i,j in E): continue
            for b in product(range(2),repeat=n):
                im=[1<<(2*p[i]+(j^b[i])) for i in range(n) for j in range(2)]
                autos.append([L.index(im[i]|im[j]) for i,j in combinations(range(2*n),2)])
        print("graph",n,E,flush=True)
        data=[2*n,len(L),*L,len(H),*H,len(autos),*(j for p in autos for j in p)]
        subprocess.run([exe],input=' '.join(map(str,data)),text=True,check=True)
```
