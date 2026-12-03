```python
from pathlib import Path
import subprocess
w = Path("order22_run")
(w/"game.hpp").write_text(r'''
#include "base.hpp"
bool guard1(const A&a,int n,M robber){
 // True if some opening wins. Robber vertices are specified by robber.
 M s[24],l[24],r[24];
 for(int i=0;i<n;++i){l[i]=a[i]|bit(i);s[i]=robber&~l[i];}
 while(true){
  for(int i=0;i<n;++i){
   M t=0;EACH(j,s[i])t|=l[j];r[i]=t;
   if(!s[i])return true;
  }
  bool ch=false;
  for(int i=0;i<n;++i){
   M t=s[i];EACH(j,l[i])t&=r[j];
   ch|=t!=s[i];s[i]=t;
  }
  if(!ch)return false;
 }
}
vector<M> hard(const A&a,int n){
 vector<M> cs;M s=all(n);while(s){M k=comp(a,s);s^=k;if(!dismantle(a,k))cs.push_back(k);}
 return cs;
}
struct Seed{
 A a;int f,d;vector<M> cs,mask,phase;M possible=0;
 Seed(A a0,int f0,int d0):a(a0),f(f0),d(d0){
  cs=hard(a,f);
  M avail=0;for(int i=0;i<f;++i)if(pc(a[i])<d)avail|=bit(i);
  for(M x=avail;x;x=(x-1)&avail){
   if(pc(x)>=d)continue;
   extend(a,f+1,x|bit(f));
   if(!p6(a,f+2)){
    M cbit=0;
    for(int j=0;j<(int)cs.size();++j)
     if(!(x&cs[j]) || !guard1(a,f+2,cs[j])){cbit|=bit(j);if(x&cs[j])possible|=bit(j);}
    if(cbit){mask.push_back(x);phase.push_back(cbit);}
   }
   undo(a,f+1);
  }
 }
};
''')
(w/"scan.cpp").write_text(r'''
#include "game.hpp"
int main(int argc,char**argv){
 int h=stoi(argv[1]),d=stoi(argv[2]),f=h-d-1;
 ifstream in("F"+to_string(f)+"d"+to_string(d));assert(in);
 string s;long long ns=0,ok=0,raw=0;map<int,int> hist;int mx=0;
 while(getline(in,s)){
  ++ns;Seed b(decode(s),f,d);if(!b.possible)continue;
  M joined=0;int t=0;
  for(int k=0;k<(int)b.mask.size();++k)if(b.phase[k]&b.possible){++t;joined|=b.mask[k];}
  bool con=true;M rem=all(f);while(rem){M c=comp(b.a,rem);rem^=c;if(!(joined&c))con=false;}
  if(!con)continue;
  ++ok;raw+=t;mx=max(mx,t);++hist[t/10];
 }
 cout<<h<<" "<<d<<" seeds "<<ns<<" viable "<<ok<<" legal single masks "<<raw<<" max "<<mx<<" bins ";
 for(auto kv:hist)cout<<kv.first*10<<":"<<kv.second<<" ";cout<<endl;
}
''')
subprocess.run(["g++","-std=c++17","-O3","scan.cpp","-o","scan"],cwd=w,check=True)
for h,ds in [(14,[7,6,5,4,3]),(15,[6,5,4,3])]:
    for d in ds:
        z=subprocess.run(["./scan",str(h),str(d)],cwd=w,text=True,capture_output=True,timeout=60,check=True)
        print(z.stdout.strip(),flush=True)
```
