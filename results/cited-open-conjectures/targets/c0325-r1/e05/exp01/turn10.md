```python
# A complete finite-state sweep for a blue parallel class of size six
# in (8,9). In the dual, send its line (six blues and p) to infinity.
# There are now three finite blue anchors and eight finite red targets.
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using P=array<int,11>; using U=uint64_t;
int pc(int x){return __builtin_popcount((unsigned)x);}
int anchor[11],target[11];
struct Move{P p;int used,hit;};
struct Result{int word,meet=0;long long back=0,front=0;};
using Clock=chrono::steady_clock;
auto deadline=Clock::now();
struct Cutoff{};
long long calls=0;
void tick(){if((++calls&131071)==0&&Clock::now()>deadline)throw Cutoff{};}
U key(const P&p,int used){
 U v=used;
 for(int x:p)v=(v<<4)|x;
 return v;
}
// At p the crossing blocks are monochrome. At a marked blue direction,
// every anchor belongs to a block containing exactly one red target.
// At least one all-target block has size >=2 to witness this infinity blue.
template<class F> void blocks(const P&in,P&out,int i,bool mark,bool backward,
                              bool witness,int hit,F&emit){
 if(i==11){if(!mark||witness)emit(out,hit);return;}
 int na=0,nt=0,targets=0;
 for(int j=i;j<11;j++){
  if(j>i&&(backward?in[j-1]<in[j]:in[j-1]>in[j]))break;
  int z=in[j];na+=anchor[z]!=0;nt+=target[z]!=0;targets|=target[z];
  if(mark?(na&&nt>1):(na&&nt))break;
  if(mark&&na&&!nt)continue;
  for(int h=i;h<=j;h++)out[h]=in[i+j-h];
  blocks(in,out,j+1,mark,backward,witness||(!na&&nt>=2),
         hit|(mark&&na?targets:0),emit);
 }
}
template<class F> void moves(const P&p,int used,int marks,bool bw,F&emit){
 if(marks<6){
  P q;
  auto send=[&](const P&v,int h){emit(v,used,h);};
  blocks(p,q,0,true,bw,false,0,send);
 }
 // Each anchor has two red incidences left after the six marked
 // directions. Unsafety forces those two to be one triple reversal.
 // Hence there is no other ordinary reversal, and no ordinary crossing
 // involving two anchors. Disjoint simultaneous triples may be serialized.
 for(int i=0;i<9;i++){
  int x=p[i],y=p[i+1],z=p[i+2];
  if(bw?!(x>y&&y>z):!(x<y&&y<z))continue;
  int a=anchor[x]|anchor[y]|anchor[z];
  if(pc(a)!=1||(a&used))continue;
  P q=p;swap(q[i],q[i+2]);emit(q,used|a,0);
 }
}
struct Search{
 // At the cut retain only inclusion-maximal sets of witnessed red targets.
 unordered_map<U,vector<unsigned char>> cut;
 array<unordered_set<U>,6> seen;
 Result result;
 vector<string> witness;
 vector<P> fpath,bpath;
 Search(int w):result{w}{}
 bool insert(U k,int h){
  auto& v=cut[k];
  for(int t:v)if((t&h)==h)return false;
  v.erase(remove_if(v.begin(),v.end(),[&](int t){return (t&h)==t;}),v.end());
  v.push_back(h);return true;
 }
 void back(const P&p,int used,int hit,int d){
  tick();
  if(d==4){insert(key(p,used),hit);return;}
  if(!seen[d].insert((key(p,used)<<8)|hit).second)return;
  auto go=[&](const P&q,int u,int h){back(q,u,hit|h,d+1);};
  moves(p,used,d-pc(used),true,go);
 }
 bool front(const P&p,int used,int hit,int d){
  tick();
  if(d==5){
   auto it=cut.find(key(p,7^used));
   if(it==cut.end())return false;
   result.meet=1;
   for(int h:it->second)if((hit|h)==255)return true;
   return false;
  }
  if(!seen[d].insert((key(p,used)<<8)|hit).second)return false;
  bool found=false;
  auto go=[&](const P&q,int u,int h){if(!found&&front(q,u,hit|h,d+1)){
   found=true;fpath.push_back(q);
  }};
  moves(p,used,d-pc(used),false,go);return found;
 }
 bool run(){
  P first,last;int a=0,b=0;
  for(int i=0;i<11;i++){
   first[i]=i;last[i]=10-i;
   if(result.word>>i&1){anchor[i]=1<<a++;target[i]=0;}
   else{anchor[i]=0;target[i]=1<<b++;}
  }
  back(last,0,0,0);result.back=cut.size();
  for(auto&v:seen)v.clear();
  bool found=false;P q;
  auto start=[&](const P&v,int h){if(!found&&front(v,0,0,0)){found=true;fpath.push_back(v);}};
  blocks(first,q,0,false,false,false,0,start);
  for(auto&v:seen)result.front+=v.size();
  return found;
 }
};
int main(){
 deadline=Clock::now()+chrono::seconds(247);
 vector<int> words;
 for(int w=0;w<2048;w++)if(pc(w)==3){
  int rev=0;for(int i=0;i<11;i++)rev|=((w>>i)&1)<<(10-i);
  if(w<=rev)words.push_back(w);
 }
 cout<<"initial words modulo reversal "<<words.size()<<endl;
 long long back=0,front=0;int done=0,overlap=0;
 for(int w:words){
  try{
   Search s(w);bool ok=s.run();
   if(ok){
    cout<<"compatible full sweep at word "<<w<<" after-p through cut:";
    for(auto it=s.fpath.rbegin();it!=s.fpath.rend();it++){
     cout<<" ";for(int x:*it)cout<<char('A'+x);
    }
    cout<<" (real coordinates not certified)"<<endl;return 0;
   }
   back+=s.result.back;front+=s.result.front;overlap+=s.result.meet;done++;
   if(done%20==0)cout<<"finished "<<done<<" of "<<words.size()<<endl;
  }catch(const Cutoff&){cout<<"time cutoff at word "<<w<<endl;break;}
 }
 cout<<"UNSAT words "<<done<<" unresolved "<<words.size()-done
     <<" words with a complementary cut before red witnesses "<<overlap
     <<" total distinct backward cut keys "<<back
     <<" forward interior states "<<front<<endl;
}
'''
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    subprocess.run(["./s"],cwd=p,check=True,timeout=265)
```
