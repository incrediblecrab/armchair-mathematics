```python
from pathlib import Path
import subprocess, tempfile, time

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using M=unsigned;using A=array<M,24>;
M b(int i){return 1u<<i;} M U(int n){return b(n)-1;}
int wt(M x){return __builtin_popcount(x);}int id(M x){return __builtin_ctz(x);}
#define EACH(i,m) for(M _##i=(m);_##i;_##i&=_##i-1)if(int i=id(_##i);true)
void add(A&a,int v,M x){a[v]=x;EACH(i,x)a[i]|=b(v);}
void pop(A&a,int v){EACH(i,a[v])a[i]^=b(v);a[v]=0;}
bool chain(const A&a,int u,M no,int k){
 M c=a[u]&~no;if(k==1)return c;
 EACH(j,c)if(chain(a,j,no|a[u]|b(j),k-1))return true;return false;
}
bool p6(const A&a,int n){
 for(int i=0;i<n;++i)if(chain(a,i,b(i),5))return true;return false;
}
M comp(const A&a,M rem){
 M s=rem&-rem,q=s;while(q){int v=id(q);q&=q-1;M t=a[v]&rem&~s;s|=t;q|=t;}return s;
}
bool cop1(const A&a,M s){
 while(s&(s-1)){M del=0;EACH(i,s){M t=a[i]&s;
 EACH(j,t)if(!(t&~(a[j]|b(j)))){del=b(i);break;}if(del)break;}
 if(!del)return false;s^=del;}return true;
}
bool difficult(const A&a,M s){
 while(s){M k=comp(a,s);if(!cop1(a,k))return true;s^=k;}return false;
}
bool fold(const A&a,int n){
 for(int i=0;i<n;++i)for(int j=0;j<n;++j)
 if(i!=j && !(a[i]&~(a[j]|b(j))))return true;return false;
}
string g6(const A&a,const vector<int>&p){
 string s(1,char(63+p.size()));int k=0,v=0;
 for(int j=1;j<(int)p.size();++j)for(int i=0;i<j;++i){
 v=v*2+!!(a[p[i]]&b(p[j]));if(++k==6){s+=char(63+v);v=k=0;}}
 if(k)s+=char(63+(v<<(6-k)));return s;
}
string canon(const A&a,vector<M> cells){
 while(true){vector<M> next;for(M c:cells){if(!(c&(c-1))){next.push_back(c);continue;}
 map<string,M> split;EACH(i,c){string key;for(M t:cells)key+=char(wt(a[i]&t));split[key]|=b(i);}
 for(auto &kv:split)next.push_back(kv.second);}
 if(next.size()==cells.size())break;cells.swap(next);}
 int pos=-1,sz=100;for(int i=0;i<(int)cells.size();++i){int z=wt(cells[i]);if(z>1&&z<sz){sz=z;pos=i;}}
 if(pos<0){vector<int> p;for(M c:cells)p.push_back(id(c));return g6(a,p);}
 M c=cells[pos],done=0;string res;
 EACH(i,c){bool twins=false;EACH(j,done)if(!((a[i]^a[j])&~(b(i)|b(j)))){twins=true;break;}
 if(twins)continue;done|=b(i);auto t=cells;t[pos]^=b(i);t.insert(t.begin()+pos,b(i));
 string z=canon(a,t);if(res.empty()||z<res)res=z;}return res;
}
bool one(const A&a,int n,M rob){
 M s[24],l[24],r[24];for(int i=0;i<n;++i){l[i]=a[i]|b(i);s[i]=rob&~l[i];}
 while(true){for(int i=0;i<n;++i){if(!s[i])return true;
 M z=0;EACH(j,s[i])z|=l[j];r[i]=z;}
 bool ch=false;for(int i=0;i<n;++i){M t=s[i];EACH(j,l[i])t&=r[j];ch|=s[i]!=t;s[i]=t;}
 if(!ch)return false;}
}
bool two(const A&a,int n,M rob){
 M l[24],s[24][24],r[24][24],q[24][24];
 for(int i=0;i<n;++i)l[i]=a[i]|b(i);
 for(int i=0;i<n;++i)for(int j=0;j<n;++j)s[i][j]=rob&~(l[i]|l[j]);
 while(true){
 for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M u=s[i][j],z=0;if(!u)return true;EACH(k,u)z|=l[k];r[i][j]=r[j][i]=z;}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j){
 M t=rob;EACH(k,l[j])t&=r[i][k];q[i][j]=t;}
 bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M t=s[i][j];EACH(k,l[i])t&=q[k][j];ch|=t!=s[i][j];s[i][j]=s[j][i]=t;}
 if(!ch)return false;}
}
vector<A> seeds(int f,int d){
 vector<A> prev(1);for(int n=1;n<=f;++n){vector<A> next;unordered_set<string> seen;
 for(A&a:prev){M av=0;int md=d;for(int i=0;i<n-1;++i){int k=wt(a[i]);md=min(md,k);if(k<d)av|=b(i);}
 for(M x=av;;x=(x-1)&av){int z=wt(x);
 if(z<=d&&z<=md+1){bool ok=true;for(int i=0;i<n-1&&ok;++i)ok=wt(a[i])+!!(x&b(i))>=z;
 if(ok){add(a,n-1,x);if(!p6(a,n)&&(n<f||difficult(a,U(n)))&&seen.insert(canon(a,{U(n)})).second)next.push_back(a);pop(a,n-1);}}
 if(!x)break;}}prev.swap(next);}return prev;
}
int h,d,f,amb; long long viable=0,steps=0,leaves=0,tests=0,leg=0,sing=0,pairs=0;
set<string> cores;
void outer(A a){
 vector<M> masks;M av=0;for(int i=0;i<h;++i)if(wt(a[i])<amb)av|=b(i);
 for(M x=av;x;x=(x-1)&av)if(wt(x)<amb){
 add(a,h+1,b(h)|x);if(!p6(a,h+2)){++leg;if(!two(a,h+2,U(h))){++sing;masks.push_back(x);}}pop(a,h+1);}
 for(int i=0;i<(int)masks.size();++i){add(a,h+1,b(h)|masks[i]);
 for(int j=i;j<(int)masks.size();++j){M x=masks[j];bool ok=true;EACH(k,x)if(wt(a[k])>=amb)ok=false;
 if(ok){add(a,h+2,b(h)|x);if(!two(a,h+3,U(h))){++pairs;if(pairs<=4)cout<<"PAIR "<<masks[i]<<" "<<x<<endl;}pop(a,h+2);}}pop(a,h+1);}
}
struct Search{
 A a;vector<M> masks;M rob;
 void grow(int t,int lo){
  ++steps;int v=f+1+t;
  if(t==d){
   ++leaves;if(comp(a,U(h))!=U(h)||(h==14&&fold(a,h)))return;
   for(int i=0;i<h;++i)if(!difficult(a,U(h)&~(a[i]|b(i))))return;
   ++tests;if(two(a,h,U(h)))return;
   string key=canon(a,{U(h)});if(cores.insert(key).second){outer(a);
   if(cores.size()<=100)cout<<"CORE "<<key<<" fold "<<fold(a,h)<<endl;}return;
  }
  M av=0;for(int i=0;i<v;++i)if(wt(a[i])<d)av|=b(i);
  if(!(av&b(f)))return;
  for(int z=lo;z<(int)masks.size();++z){M x=masks[z];if(x&~av)continue;
   M edges=av&~U(f+1);for(M e=edges;;e=(e-1)&edges){
    if(wt(e|x)<d){add(a,v,e|x|b(f));
    if(!p6(a,v+1)&&!one(a,v+1,rob))grow(t+1,z);pop(a,v);}if(!e)break;}
  }
 }
 void run(A seed){
  a=seed;rob=U(f);M av=0;for(int i=0;i<f;++i)if(wt(a[i])<d)av|=b(i);
  M joined=0;masks.clear();
  for(M x=av;;x=(x-1)&av){
   if(wt(x)<d&&(x||h==15)){add(a,f+1,x|b(f));
   if(!p6(a,f+2)&&!one(a,f+2,rob)){masks.push_back(x);joined|=x;}pop(a,f+1);}
   if(!x)break;
  }
  for(M rem=rob;rem;){M c=comp(a,rem);if(!(c&joined))return;rem^=c;}
  ++viable;grow(0,0);
 }
};
int main(int argc,char**argv){
 h=atoi(argv[1]);d=atoi(argv[2]);amb=21-h;f=h-d-1;
 vector<A> ss=seeds(f,d);int i=0;cout<<"START "<<h<<" "<<d<<" seeds "<<ss.size()<<endl;
 for(auto a:ss){Search s;s.run(a);++i;
 if(i%1000==0)cout<<"progress "<<i<<" "<<viable<<" "<<steps<<" "<<cores.size()<<endl;}
 cout<<"DONE h,d,seeds,viable,steps,leaves,tests,cores,singleP6free,singleResist,pairResist "
 <<h<<" "<<d<<" "<<i<<" "<<viable<<" "<<steps<<" "<<leaves<<" "<<tests<<" "<<cores.size()<<" "<<leg<<" "<<sing<<" "<<pairs<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    for h,d,lim in [(14,7,48),(14,6,40),(14,5,45),(14,4,22),(14,3,12),
                    (15,3,17),(15,4,18),(15,6,36),(15,5,34)]:
        try:
            r=subprocess.run(["./s",str(h),str(d)],cwd=p,capture_output=True,text=True,timeout=lim,check=True)
            print(r.stdout.strip(),flush=True)
        except subprocess.TimeoutExpired as e:
            lines=(e.stdout or b"").decode().splitlines()
            print("TIME LIMIT",h,d,"first/last",lines[:2],lines[-4:],flush=True)
```
