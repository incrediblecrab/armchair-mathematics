```python
from pathlib import Path
import tempfile, subprocess, time

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using M=unsigned;using A=array<M,24>;
M B(int i){return 1u<<i;} M U(int n){return B(n)-1;}
int w(M x){return __builtin_popcount(x);}int id(M x){return __builtin_ctz(x);}
#define E(i,m) for(M _##i=(m);_##i;_##i&=_##i-1)if(int i=id(_##i);true)
void add(A&a,int v,M x){a[v]=x;E(i,x)a[i]|=B(v);}
M comp(const A&a,M rem){M q=rem&-rem,s=q;while(q){int v=id(q);q&=q-1;M z=a[v]&rem&~s;s|=z;q|=z;}return s;}
bool hard(const A&a,M s){while(s&(s-1)){M del=0;E(i,s){M t=a[i]&s;E(j,t)if(!(t&~(a[j]|B(j)))){del=B(i);break;}if(del)break;}
 if(!del)return true;s^=del;}return false;}
bool difficult(const A&a,M s){while(s){M k=comp(a,s);if(hard(a,k))return true;s^=k;}return false;}
bool chain(const A&a,int u,M no,int k){M c=a[u]&~no;if(k==1)return c;E(j,c)if(chain(a,j,no|a[u]|B(j),k-1))return true;return false;}
bool p6(const A&a,int n){for(int i=0;i<n;++i)if(chain(a,i,B(i),5))return true;return false;}
bool fold(const A&a,int n){for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(i!=j && !(a[i]&~(a[j]|B(j))))return true;return false;}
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
bool one(const A&a,int n,M rob){M s[24],z[24];for(int i=0;i<n;++i)s[i]=rob&~(a[i]|B(i));
 while(true){for(int i=0;i<n;++i){if(!s[i])return true;M v=s[i];E(j,s[i])v|=a[j];z[i]=v;}
 bool ch=false;for(int i=0;i<n;++i){M v=s[i];E(j,a[i]|B(i))v&=z[j];ch|=v!=s[i];s[i]=v;}if(!ch)return false;}}
bool two(const A&a,int n,M rob){M l[24],s[24][24],z[24][24],t[24][24];
 for(int i=0;i<n;++i)l[i]=a[i]|B(i);for(int i=0;i<n;++i)for(int j=0;j<=i;++j)s[i][j]=rob&~(l[i]|l[j]);
 while(true){for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M v=s[i][j];if(!v)return true;E(k,s[i][j])v|=a[k];z[i][j]=z[j][i]=v;}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j){M v=rob;E(k,l[j])v&=z[i][k];t[i][j]=v;}
 bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M v=s[i][j];E(k,l[i])v&=t[k][j];ch|=v!=s[i][j];s[i][j]=v;}if(!ch)return false;}}
vector<A> seeds(int f,int d,bool ff){
 vector<A> prev(1);for(int n=1;n<=f;++n){vector<A> next;unordered_set<string> seen;
 for(const A&a:prev){M av=0;for(int i=0;i<n-1;++i)if(w(a[i])<d)av|=B(i);
 for(M x=av;;x=(x-1)&av){int z=w(x);bool ok=z<=d&&(n<f||z>0||!ff);
 for(int i=0;i<n-1&&ok;++i)ok=w(a[i])+!!(x&B(i))>=z;
 if(ok){A q=a;add(q,n-1,x);if(!p6(q,n)&&(n<f||difficult(q,U(n)))&&seen.insert(canon(q,{U(n)})).second)next.push_back(q);}
 if(!x)break;}}prev.swap(next);}return prev;
}
int h,d,f,amb;bool ff;set<string> answers;
long long visits=0,finished=0,p6free=0,resist=0,nfold=0,npair=0;
void outer(const A&a,const string&key){
 M av=0;for(int i=0;i<h;++i)if(w(a[i])<amb)av|=B(i);
 vector<M> ms;
 for(M x=av;x;x=(x-1)&av)if(w(x)<amb){A q=a;add(q,h+1,x|B(h));
 if(!p6(q,h+2)){++p6free;if(!two(q,h+2,U(h))){++resist;ms.push_back(x);}}}
 int np=0;for(int i=0;i<(int)ms.size();++i)for(int j=i;j<(int)ms.size();++j){
 A q=a;add(q,h+1,ms[i]|B(h));add(q,h+2,ms[j]|B(h));bool ok=true;
 for(int k=0;k<h;++k)ok&=w(q[k])<=amb;
 if(ok&&!two(q,h+3,U(h)))++np;}
 npair+=np;if(np)cout<<"PAIRCORE "<<key<<" "<<np<<endl;
}
struct Search{
 A a;M rob;vector<M> ms;vector<vector<unsigned char>> pv;int sel[9];vector<vector<int>> autos;
 void aut(int i,M used,vector<int>&p){if(i==f){vector<int> tr;bool diff=false;
  for(int j=0;j<(int)ms.size();++j){M y=0;E(k,ms[j])y|=B(p[k]);int k=lower_bound(ms.begin(),ms.end(),y)-ms.begin();assert(k<(int)ms.size()&&ms[k]==y);tr.push_back(k);diff|=k!=j;}if(diff)autos.push_back(tr);return;}
  for(int j=0;j<f;++j){if(used&B(j)||w(a[j])!=w(a[i])||!!(rob&B(j))!=!!(rob&B(i)))continue;
   bool ok=true;for(int k=0;k<i&&ok;++k)ok=!!(a[k]&B(i))==!!(a[p[k]]&B(j));if(ok){p[i]=j;aut(i+1,used|B(j),p);}}
 }
 void grow(const A&a,int t,int lo,M av,const vector<int>&st){
  ++visits;int v=f+1+t;
  if(t==d){
   ++finished;if(comp(a,U(h))!=U(h))return;bool fd=fold(a,h);if(ff&&fd)return;
   for(int i=0;i<h;++i)if(i!=f&&!difficult(a,U(h)&~(a[i]|B(i))))return;
   if(!two(a,h,U(h))){auto key=canon(a,{U(h)});if(answers.insert(key).second){
    nfold+=fd;if(h<15||!fd)cout<<"KERNEL "<<key<<endl;
    if(h==15)outer(a,key);}}return;
  }
  for(int z=lo;z<(int)ms.size();++z){M x=ms[z];if(x&~av)continue;M req=x|B(f),may=0;bool ok=true;
   for(int ai:st)if(autos[ai][z]<z){ok=false;break;}if(!ok)continue;
   for(int j=0;j<t;++j){int k=pv[sel[j]][z],i=f+1+j;if(w(a[i])==d)k&=1;if(!k){ok=false;break;}
   if(k==2)req|=B(i);if(k==3)may|=B(i);}
   if(!ok||w(req)>d)continue;vector<int> ns;for(int ai:st)if(autos[ai][z]==z)ns.push_back(ai);
   sel[t]=z;M av2=av;E(i,x)if(w(a[i])+1==d)av2^=B(i);
   for(M e=may;;e=(e-1)&may){if(w(req|e)<=d){A q=a;add(q,v,req|e);
    bool lex=true;for(int j=0;j<t&&lex;++j)if(sel[j]==sel[j+1]){
     int u=f+1+j;M dif=(q[u]^q[u+1])&~(B(u)|B(u+1));
     if(dif&&(q[u]&(dif&-dif)))lex=false;}
    if(lex&&!p6(q,v+1)&&!one(q,v+1,rob))grow(q,t+1,z,av2,ns);}
    if(!e)break;}
  }
 }
 void run(const A&seed,M c){
  a=seed;rob=c;M av=0;for(int i=0;i<f;++i)if(w(a[i])<d)av|=B(i);
  for(M x=av;;x=(x-1)&av){if(w(x)<d&&(x||!ff)){A q=a;add(q,f+1,x|B(f));
   if(!p6(q,f+2)&&!one(q,f+2,c))ms.push_back(x);}if(!x)break;}
  M hit=0;for(M x:ms)hit|=x;for(M rem=U(f);rem;){M cc=comp(a,rem);if(!(hit&cc))return;rem^=cc;}
  sort(ms.begin(),ms.end());int m=ms.size();vector<int> p(f);aut(0,0,p);
  sort(autos.begin(),autos.end());autos.erase(unique(autos.begin(),autos.end()),autos.end());
  vector<int> st(autos.size());iota(st.begin(),st.end(),0);
  pv.assign(m,vector<unsigned char>(m));for(int i=0;i<m;++i)for(int j=i;j<m;++j){
   A q=a;add(q,f+1,ms[i]|B(f));int val=0;
   for(int e=0;e<=1;++e){A l=q;add(l,f+2,ms[j]|B(f)|(e?B(f+1):0));bool ok=true;
   for(int k=0;k<f+3;++k)ok&=w(l[k])<=d;if(ok&&!p6(l,f+3)&&!one(l,f+3,c))val|=1<<e;}
   pv[i][j]=pv[j][i]=val;}
  grow(a,0,0,av,st);
 }
};
int main(int argc,char**argv){
 h=atoi(argv[1]);d=atoi(argv[2]);ff=atoi(argv[3]);f=h-d-1;amb=21-h;
 int z=0;auto ss=seeds(f,d,ff);cout<<"START seeds "<<ss.size()<<endl;
 for(const auto&a:ss){for(M s=U(f);s;){M c=comp(a,s);s^=c;if(hard(a,c)){Search t;t.run(a,c);}}
 if(++z%500==0)cout<<"PROGRESS "<<z<<" visits "<<visits<<" cores "<<answers.size()<<endl;}
 cout<<"DONE h d ff seeds visits leaves cores folded singleP6free singleResistant resistantPairs "<<h<<" "<<d<<" "<<ff<<" "<<z<<" "<<visits<<" "<<finished<<" "<<answers.size()<<" "<<nfold<<" "<<p6free<<" "<<resist<<" "<<npair<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'a.cpp').write_text(src)
    subprocess.run(['g++','-O3','-std=c++17','a.cpp','-o','a'],cwd=p,check=True)
    for h,d,ff,limit in [(12,6,1,25),(13,6,1,30),(15,5,0,115),(15,6,1,100)]:
        start=time.monotonic()
        try:
            q=subprocess.run(['./a',str(h),str(d),str(ff)],cwd=p,capture_output=True,text=True,timeout=limit,check=True)
            out=q.stdout
        except subprocess.TimeoutExpired as e:
            out=(e.stdout or b'').decode()+'TIME LIMIT'
        lines=out.splitlines()
        print((h,d,ff),round(time.monotonic()-start,1),
              '\n'+'\n'.join(s for s in lines if not s.startswith('PROGRESS')),
              '\nlast progress', [s for s in lines if s.startswith('PROGRESS')][-1:], flush=True)
```
