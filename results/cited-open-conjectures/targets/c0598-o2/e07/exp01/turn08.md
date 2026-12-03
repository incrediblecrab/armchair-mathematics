```python
from pathlib import Path
import tempfile, subprocess, time

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;using M=unsigned;using A=array<M,18>;
M B(int i){return 1u<<i;}M U(int n){return B(n)-1;}int w(M x){return __builtin_popcount(x);}int id(M x){return __builtin_ctz(x);}
#define E(i,m) for(M _##i=(m);_##i;_##i&=_##i-1)if(int i=id(_##i);true)
void add(A&a,int v,M x){a[v]=x;E(i,x)a[i]|=B(v);}
M comp(const A&a,M rem){M q=rem&-rem,s=q;while(q){int v=id(q);q&=q-1;M z=a[v]&rem&~s;s|=z;q|=z;}return s;}
bool hard(const A&l,const A&r,M s){while(s&(s-1)){M del=0;E(i,s){M t=r[i]&s;E(j,l[i]&s)if(!(t&~(l[j]|B(j)))){del=B(i);break;}if(del)break;}
 if(!del)return true;s^=del;}return false;}
bool difficult(const A&a,M s){while(s){M k=comp(a,s);if(hard(a,a,k))return true;s^=k;}return false;}
bool chain(const A&l,const A&r,int u,M no,int k){M c=l[u]&~no;if(k==1)return c;E(j,c)if(chain(l,r,j,no|r[u]|B(j),k-1))return true;return false;}
bool p6(const A&l,const A&r,int n){for(int i=0;i<n;++i)if(chain(l,r,i,B(i),5))return true;return false;}
string canon(const A&a,vector<M> cells){
 while(true){vector<M> nc;for(M c:cells){if(!(c&(c-1))){nc.push_back(c);continue;}map<string,M> split;
 E(i,c){string k;for(M t:cells)k+=char(w(a[i]&t));split[k]|=B(i);}for(auto&kv:split)nc.push_back(kv.second);}
 if(nc.size()==cells.size())break;cells.swap(nc);}
 int pos=-1,sz=100;for(int i=0;i<(int)cells.size();++i){int k=w(cells[i]);if(k>1&&k<sz){sz=k;pos=i;}}
 if(pos<0){string s(1,char(63+cells.size()));int k=0,v=0;for(int j=1;j<(int)cells.size();++j)for(int i=0;i<j;++i){
 v=v*2+!!(a[id(cells[i])]&cells[j]);if(++k==6){s+=char(63+v);v=k=0;}}if(k)s+=char(63+(v<<(6-k)));return s;}
 M c=cells[pos],done=0;string res;E(i,c){bool twin=false;E(j,done)if(!((a[i]^a[j])&~(B(i)|B(j)))){twin=true;break;}
 if(twin)continue;done|=B(i);auto t=cells;t[pos]^=B(i);t.insert(t.begin()+pos,B(i));auto s=canon(a,t);
 if(res.empty()||s<res)res=s;}return res;
}
bool one(const A&l,const A&r,int n,M rob){M s[18],z[18];for(int i=0;i<n;++i)s[i]=rob&~(l[i]|B(i));
 while(true){for(int i=0;i<n;++i){if(!s[i])return true;M v=s[i];E(j,s[i])v|=r[j];z[i]=v;}
 bool ch=false;for(int i=0;i<n;++i){M v=s[i];E(j,l[i]|B(i))v&=z[j];ch|=v!=s[i];s[i]=v;}if(!ch)return false;}}
bool two(const A&l,const A&r,int n,M rob){M a[18],s[18][18],z[18][18],t[18][18];
 for(int i=0;i<n;++i)a[i]=l[i]|B(i);for(int i=0;i<n;++i)for(int j=0;j<=i;++j)s[i][j]=rob&~(a[i]|a[j]);
 while(true){for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M v=s[i][j];if(!v)return true;E(k,s[i][j])v|=r[k];z[i][j]=z[j][i]=v;}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j){M v=rob;E(k,a[j])v&=z[i][k];t[i][j]=v;}
 bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M v=s[i][j];E(k,a[i])v&=t[k][j];ch|=v!=s[i][j];s[i][j]=v;}if(!ch)return false;}}
vector<A> seeds(int f,int d){
 vector<A> prev(1);for(int n=1;n<=f;++n){vector<A> next;unordered_set<string> seen;
 for(const A&a:prev){M av=0;for(int i=0;i<n-1;++i)if(w(a[i])<d)av|=B(i);
 for(M x=av;;x=(x-1)&av){int z=w(x);bool ok=z<=d&&(n<f||z>0);
 for(int i=0;i<n-1&&ok;++i)ok=w(a[i])+!!(x&B(i))>=z;
 if(ok){A q=a;add(q,n-1,x);if(!p6(q,q,n)&&(n<f||difficult(q,U(n)))&&seen.insert(canon(q,{U(n)})).second)next.push_back(q);}
 if(!x)break;}}prev.swap(next);}return prev;
}
int h,d=6,f;set<string> answers;long long tuples=0,branches=0,games=0;
void solve(A l,A r){
 ++branches;
 for(int i=f+1;i<h;++i){int k=w(l[i]);if(k>d)return;if(k==d){E(j,r[i]&~l[i])r[j]^=B(i);r[i]=l[i];}}
 for(int i=0;i<h;++i)for(int j=0;j<h;++j)if(i!=j&&!(r[i]&~(l[j]|B(j))))return;
 for(int i=0;i<h;++i)if(i!=f){
  M rem=U(h)&~(l[i]|B(i));bool survives=false;
  while(rem){M c=comp(r,rem);rem^=c;if(hard(l,r,c)){survives=true;break;}}
  if(!survives)return;
 }
 if(p6(l,r,h))return;
 for(int i=0;i<h;++i)if(i!=f){
  M rem=U(h)&~(l[i]|B(i));bool survives=false;
  while(rem){M c=comp(r,rem);rem^=c;if(!one(l,r,h,c)){survives=true;break;}}
  if(!survives)return;
 }
 ++games;if(two(l,r,h,U(h)))return;
 int best=-100,bi=-1,bj=-1;for(int i=f+1;i<h;++i){E(j,(r[i]&~l[i])&~U(i+1)){
 int score=10*(w(l[i])+w(l[j]))-w(r[i]&~l[i])-w(r[j]&~l[j]);if(score>best){best=score;bi=i;bj=j;}}}
 if(bi<0){assert(!p6(l,l,h)&&comp(l,U(h))==U(h));string s=canon(l,{U(h)});if(answers.insert(s).second)cout<<"CORE "<<s<<endl;return;}
 A q=r;q[bi]^=B(bj);q[bj]^=B(bi);solve(l,q);l[bi]|=B(bj);l[bj]|=B(bi);solve(l,r);
}
struct Search{
 A a{};M rob,cc[16];int nc=0,sel[9];vector<M> ms,suffix;vector<vector<unsigned char>> pv;vector<vector<int>> autos;
 void aut(int i,M used,vector<int>&p){if(i==f){vector<int> tr;bool diff=false;
  for(int j=0;j<(int)ms.size();++j){M y=0;E(k,ms[j])y|=B(p[k]);int k=lower_bound(ms.begin(),ms.end(),y)-ms.begin();assert(k<(int)ms.size()&&ms[k]==y);tr.push_back(k);diff|=k!=j;}if(diff)autos.push_back(tr);return;}
  for(int j=0;j<f;++j){if(used&B(j)||w(a[j])!=w(a[i])||!!(rob&B(j))!=!!(rob&B(i)))continue;
   bool ok=true;for(int k=0;k<i&&ok;++k)ok=!!(a[k]&B(i))==!!(a[p[k]]&B(j));if(ok){p[i]=j;aut(i+1,used|B(j),p);}}
 }
 void grow(int t,int lo,M av,const A&l,const A&r,const vector<int>&st,M hit){
  if(t==d){for(int i=0;i<nc;++i)if(!(cc[i]&hit))return;++tuples;solve(l,r);return;}
  int v=f+1+t;
  for(int z=lo;z<(int)ms.size();++z){M x=ms[z];if(x&~av)continue;bool ok=true;
   for(int i=0;i<nc&&ok;++i)ok=(cc[i]&(hit|(av&suffix[z])));if(!ok)break;
   for(int p:st)if(autos[p][z]<z){ok=false;break;}if(!ok)continue;
   M req=x|B(f),may=req;
   for(int k=0;k<t;++k){int g=pv[sel[k]][z];if(w(l[f+1+k])==d)g&=1;if(!g){ok=false;break;}
   if(g==2)req|=B(f+1+k);if(g&2)may|=B(f+1+k);}
   if(!ok||w(req)>d)continue;A ll=l,rr=r;add(ll,v,req);add(rr,v,may);
   M next=av;E(i,x)if(w(ll[i])==d)next^=B(i);
   vector<int> ns;for(int p:st)if(autos[p][z]==z)ns.push_back(p);
   sel[t]=z;grow(t+1,z,next,ll,rr,ns,hit|x);
  }
 }
 void run(const A&seed,M c){
  a=seed;rob=c;M av=0;for(int i=0;i<f;++i)if(w(a[i])<d)av|=B(i);
  for(M rem=U(f);rem;){M k=comp(a,rem);rem^=k;cc[nc++]=k;}
  for(M x=av;x;x=(x-1)&av)if(w(x)<d){A q=a;add(q,f+1,x|B(f));
   if(!p6(q,q,f+2)&&!one(q,q,f+2,c))ms.push_back(x);}
  sort(ms.begin(),ms.end());int m=ms.size();suffix.resize(m+1);for(int i=m-1;i>=0;--i)suffix[i]=suffix[i+1]|ms[i];
  for(int i=0;i<nc;++i)if(!(cc[i]&suffix[0]))return;
  vector<int> p(f);aut(0,0,p);sort(autos.begin(),autos.end());autos.erase(unique(autos.begin(),autos.end()),autos.end());
  vector<int> st(autos.size());iota(st.begin(),st.end(),0);
  pv.assign(m,vector<unsigned char>(m));for(int i=0;i<m;++i)for(int j=i;j<m;++j){
   A q=a;add(q,f+1,ms[i]|B(f));int val=0;
   for(int e=0;e<=1;++e){A l=q;add(l,f+2,ms[j]|B(f)|(e?B(f+1):0));bool ok=true;
   for(int k=0;k<f+3;++k)ok&=w(l[k])<=d;if(ok&&!p6(l,l,f+3)&&!one(l,l,f+3,c))val|=1<<e;}
   pv[i][j]=pv[j][i]=val;}
  grow(0,0,av,a,a,st,0);
 }
};
int main(int argc,char**argv){
 h=atoi(argv[1]);f=h-d-1;auto ss=seeds(f,d);int i=0;cout<<"START "<<h<<" seeds "<<ss.size()<<endl;
 for(const A&a:ss){for(M rem=U(f);rem;){M c=comp(a,rem);rem^=c;if(hard(a,a,c)){Search t;t.run(a,c);}}
 if(++i%500==0)cout<<"PROGRESS "<<i<<" "<<tuples<<" "<<branches<<" "<<answers.size()<<endl;}
 cout<<"DONE h seeds tuples branches games cores "<<h<<" "<<i<<" "<<tuples<<" "<<branches<<" "<<games<<" "<<answers.size()<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'a.cpp').write_text(src)
    subprocess.run(['g++','-O3','-std=c++17','a.cpp','-o','a'],cwd=p,check=True)
    for h,limit in [(13,60),(15,222)]:
        start=time.monotonic()
        try:
            q=subprocess.run(['./a',str(h)],cwd=p,capture_output=True,text=True,timeout=limit,check=True)
            out=q.stdout
        except subprocess.TimeoutExpired as e:
            out=(e.stdout or b'').decode()+'TIME LIMIT'
        lines=out.splitlines()
        print(h,round(time.monotonic()-start,1),'\n'+'\n'.join(s for s in lines if not s.startswith('PROGRESS')),
              '\nlast progress',[s for s in lines if s.startswith('PROGRESS')][-2:],flush=True)
```
