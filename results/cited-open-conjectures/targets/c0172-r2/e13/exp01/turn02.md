```python
from pathlib import Path
import tempfile, subprocess, time
p = Path(tempfile.mkdtemp(prefix="indepwheel_"))
print("workspace", p, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t; using Q=uint64_t;
using V=vector<U>; using Tab=array<int,32>;
const string words[]={
"01010232","01012023","01012032","01012323","01020132","01021032","01023032","01023132",
"01201232","01202132","01203132","01203232","01210202","01210203","01210232","01210302",
"01210303","01212032","01212302","01212303","01213032","01213202","01213203","01213232",
"01230102","01230103","01230202","01230203","01231202","01231203","01232102","01232103"};
struct Hash { size_t operator()(const V& v)const {
 Q h=1469598103934665603ull; for(U x:v)h=(h^x)*1099511628211ull; return h;
}};
deque<V> rs;
unordered_map<V,int,Hash> rid;
int intern(V x){
 auto [it,ins]=rid.emplace(x,(int)rs.size());
 if(ins)rs.push_back(move(x)); return it->second;
}
int sat[16];
struct Build{
 array<vector<unsigned short>,64> g;
 void add(int x,int y,int h,int a,int b,int m){
   auto &v=g[x+4*y+16*h]; int z=sat[a]+16*sat[b]+256*sat[m];
   for(int t:v) if((t&z)==z)return;
   v.erase(remove_if(v.begin(),v.end(),[&](int t){return (t&z)==t;}),v.end());
   v.push_back(z);
 }
 int done(){ V r; for(int c=0;c<64;c++){sort(g[c].begin(),g[c].end());
   for(int z:g[c])r.push_back((c<<12)+z);} return intern(move(r)); }
};
enum Op{T0,T1,EAR,S0,S1,CHAIN,H0,H1,BASE};
Q key(int op,int a,int b){
 assert(a>=0 && b>=0 && a<(1<<29) && b<(1<<29));
 return (Q(op)<<58)|(Q(a)<<29)|b;
}
unordered_map<Q,int> memo;
int act(int op,int a,int b){
 if(!a || (!b && (op<=EAR || op==CHAIN)))return 0;
 Q ky=key(op,a,b);
 if(auto it=memo.find(ky);it!=memo.end())return it->second;
 Build v;
 for(U l:rs[a]){
   int x=(l>>12)&3,k=(l>>14)&3,h=(l>>16)&3;
   int xm=l&15,km=(l>>4)&15,hm=(l>>8)&15;
   if(op==S0 || op==S1){
     for(int t=0;t<4;t++){
       bool mk=op==S1;
       if(mk && (x==k||x==t||k==t))continue;
       v.add(x,k,t,mk?15:xm|(1<<t),mk?15:km|(1<<t),mk?15:(1<<x)|(1<<k));
     }
   } else if(op==H0 || op==H1){
     bool mk=op==H1;
     if(mk ? (x==k||x==h||k==h) : hm!=15)continue;
     v.add(x,k,0,mk?15:xm|(1<<k),mk?15:km|(1<<x),0);
   } else {
     for(U r:rs[b]){
       if(int((r>>12)&3)!=k)continue;
       int y=(r>>14)&3, rn=r&15,ym=(r>>4)&15;
       if(op==CHAIN){
         if(int((r>>16)&3)!=h || sat[km|rn]!=15)continue;
         v.add(x,y,h,xm,ym,hm|((r>>8)&15));
       } else {
         bool mk=op==T1;
         if(mk ? (x==k||k==y||x==y)
               : __builtin_popcount(unsigned(km|rn)) < (op==EAR?2:3))continue;
         v.add(x,y,0,mk?15:xm|(1<<y),mk?15:ym|(1<<x),0);
       }
     }
   }
 }
 int id=v.done(); memo.emplace(ky,id); return id;
}
unordered_map<Q,bool> inc;
bool sub(int a,int b){
 if(!a||a==b)return true;
 if(!b)return false;
 Q ky=key(0,a,b);
 if(auto it=inc.find(ky);it!=inc.end())return it->second;
 const V& rb=rs[b]; bool ok=true;
 for(U x:rs[a]){
   auto it=lower_bound(rb.begin(),rb.end(),x); // supersets have mask >= x's mask
   while(it!=rb.end() && (*it>>12)==(x>>12) && ((*it&x)!=x))++it;
   if(it==rb.end() || (*it>>12)!=(x>>12)){ok=false;break;}
 }
 inc.emplace(ky,ok);return ok;
}
int cap; bool unlim,verifyMode=false;
enum Kind{E,D,S,C};
struct Node{Tab t;int i,j,op,a,b;};
deque<Node> ns;
vector<int> buckets[4][9][9][3];
using IDs=vector<int>;
long long kept[4]{},checks[4]{},attempt[4]{};
bool spanok(int i,int j){return i<j || (i==7&&j==7);}
int label(int i){return i==8?0:i+1;} // private type 7 has placeholder label 8
bool legal(int i,int j){
 if(!spanok(i,j))return false;
 int a=label(i),b=label(j);
 return !(a==1&&(b==6||b==7)) && !(a==2&&b==6) && !(a==3&&(b==5||b==6));
}
bool adjacent(int i,int j){return spanok(i,j)&&(j==i+1||(i==6&&j==8)||(i==7&&j==7));}
bool below(const Tab& a,const Tab& b){
 for(int w=0;w<32;w++)if(!sub(a[w],b[w]))return false; return true;
}
bool add(int kind,int i,int j,int h,const Tab& t,int op,int a,int b){
 auto &z=buckets[kind][i][j][h];
 if(verifyMode)++checks[kind];else ++attempt[kind];
 for(int n:z)if(below(ns[n].t,t))return false;
 if(verifyMode){cerr<<"closure check failed\n";abort();}
 z.erase(remove_if(z.begin(),z.end(),[&](int n){return below(t,ns[n].t);}),z.end());
 z.push_back(ns.size()); ns.push_back({t,i,j,op,a,b});return true;
}
void base(int i,int j){
 Tab t;
 for(int w=0;w<32;w++){
   Build v;
   for(int x=0;x<4;x++)for(int y=0;y<4;y++){
     if((i!=7&&words[w][label(i)]-'0'!=x)||(j!=7&&words[w][label(j)]-'0'!=y))continue;
     v.add(x,y,0,i==7?1<<y:15,j==7?1<<x:15,0);
   }
   t[w]=v.done();
 }
 add(E,i,j,0,t,BASE,0,0);
}
void stage(int i,int j,int h){
 unordered_set<Q> seen;
 bool changed;
 auto calc=[&](int kind,int op,int a,int b){
   if(!seen.insert(key(op,a,b)).second)return;
   Tab t;
   for(int w=0;w<32;w++)t[w]=act(op,ns[a].t[w],b?ns[b].t[w]:0);
   if(add(kind,i,j,h,t,op,a,b))changed=true;
 };
 if(!h && adjacent(i,j))base(i,j);
 do{
   changed=false;
   for(int k=i;k<=j;k++){
     if(!spanok(i,k)||!spanok(k,j))continue;
     for(int g=0;g<=h;g++){
       int f=h-g;
       if(legal(i,j)){
         for(int u:{E,D})for(int v:{E,D}){
           IDs a=buckets[u][i][k][g], b=buckets[v][k][j][f];
           for(int x:a)for(int y:b){
             calc(D,u==E&&v==E?EAR:T0,x,y);calc(D,T1,x,y);
           }
         }
       }
       if(unlim||h<cap)for(int u:{S,C}){
         IDs a=buckets[u][i][k][g], b=buckets[S][k][j][f];
         for(int x:a)for(int y:b)calc(C,CHAIN,x,y);
       }
     }
   }
   if(legal(i,j)){
     if(unlim||h<cap)for(int u:{E,D}){
       IDs a=buckets[u][i][j][h];
       for(int x:a){calc(S,S0,x,0);calc(S,S1,x,0);}
     }
     if(unlim||h>0){
       IDs a=buckets[C][i][j][unlim?h:h-1];
       for(int x:a){calc(D,H0,x,0);calc(D,H1,x,0);}
     }
   }
 }while(changed);
}
void showtree(int n){
 auto &v=ns[n];
 const char *names[]={"T","T*","T","S","S*","C","H","H*","E"};
 cout<<names[v.op];
 if(v.op==BASE){cout<<label(v.i)<<label(v.j);return;}
 cout<<"(";showtree(v.a);if(v.b){cout<<",";showtree(v.b);}cout<<")";
}
int main(int argc,char**argv){
 for(int i=0;i<16;i++)sat[i]=__builtin_popcount(unsigned(i))>=3?15:i;
 assert(intern({})==0);ns.emplace_back();
 cap=atoi(argv[1]);unlim=cap<0;if(unlim)cap=0;assert(cap<=2);
 for(int pass=0;pass<2;pass++){
   verifyMode=pass;
   for(int l=0;l<=8;l++){
     for(int i=0;i+l<=8;i++)if(spanok(i,i+l))
       for(int h=0;h<=cap;h++)stage(i,i+l,h);
     if(!pass)cout<<"span "<<l<<" components "<<rs.size()<<" admitted "<<ns.size()-1
                   <<" cached ops "<<memo.size()<<" comparisons "<<inc.size()<<endl;
   }
 }
 for(int u:{E,D,S,C}){
   for(int i=0;i<9;i++)for(int j=0;j<9;j++)for(int h=0;h<=cap;h++)kept[u]+=buckets[u][i][j][h].size();
   cout<<"EDSC"[u]<<" retained "<<kept[u]<<" final rule images "<<checks[u]<<endl;
 }
 for(int h=0;h<=cap;h++){
   map<int,int> hist;set<string> ones;int witness=0;
   for(int n:buckets[D][0][8][h]){
     int count=0,last=0;
     for(int w=0;w<32;w++)if(ns[n].t[w]){count++;last=w;}
     hist[count]++;if(count==1){ones.insert(words[last]);if(!witness&&last==0)witness=n;}
     if(!count){cout<<"EMPTY ";showtree(n);cout<<endl;}
   }
   cout<<"budget "<<(unlim?-1:h)<<" root histogram";
   for(auto [k,v]:hist)cout<<" "<<k<<":"<<v;
   cout<<" singleton words "<<ones.size()<<endl;
   if(witness){cout<<"first-word representative ";showtree(witness);cout<<endl;}
 }
}
'''
(p/"w.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-DNDEBUG",str(p/"w.cpp"),"-o",str(p/"w")],check=True)
# intern(empty) has a side effect, so assertions must remain enabled.
subprocess.run(["g++","-std=c++17","-O3",str(p/"w.cpp"),"-o",str(p/"w")],check=True)
try:
    z=subprocess.run([str(p/"w"),"2"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=225)
    print(z.stdout.decode(), "exit",z.returncode,flush=True)
except subprocess.TimeoutExpired as e:
    print((e.stdout or b"").decode(),"cap-2 time limit",flush=True)
```
