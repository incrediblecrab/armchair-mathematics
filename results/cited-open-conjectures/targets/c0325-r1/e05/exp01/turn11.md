```python
# (8,9), five blue wires parallel. In the dual put those five points
# and p at infinity. Four finite blue anchors and eight red targets remain.
# At each of the five blue directions every anchor meets exactly one target.
# Each anchor's three remaining target incidences must be 3 or 2+1, since
# it needs an unsafe witness. A 1-target event can serve several anchors.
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
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using P=array<unsigned char,12>;using U=uint64_t;
int pc(int m){return __builtin_popcount((unsigned)m);}
int A[12],T[12],curword;
long long calls=0;
using Clock=chrono::steady_clock;
auto deadline=Clock::now();
struct Cutoff{};
void tick(){if((++calls&16383)==0&&Clock::now()>deadline)throw Cutoff{};}
U key(const P&p,int heavy,int light){
 U k=(heavy<<4)|light;for(int x:p)k=(k<<4)|x;return k;
}
struct Step{P q;int h,l,s,m;};
template<class F> void blocks(const P&p,P&q,int i,bool mark,bool back,
                              bool witness,int hit,F&send){
 if(i==12){if(!mark||witness)send(q,hit);return;}
 int na=0,nt=0,targets=0;
 for(int j=i;j<12;j++){
  if(j>i&&(back?p[j-1]<p[j]:p[j-1]>p[j]))break;
  int x=p[j];na+=!!A[x];nt+=!!T[x];targets|=T[x];
  if(mark?(na&&nt>1):(na&&nt))break;
  if(mark&&na&&!nt)continue;
  for(int z=i;z<=j;z++)q[z]=p[i+j-z];
  blocks(p,q,j+1,mark,back,witness||(!na&&nt>=2),
         hit|(mark&&na?targets:0),send);
 }
}
template<class F> void moves(const Step&s,bool back,F&send){
 const P&p=s.q;
 if(s.m<5){
  P q;
  auto stage=[&](const P&v,int hit){send(Step{v,s.h,s.l,s.s|hit,s.m+1});};
  blocks(p,q,0,true,back,false,0,stage);
 }
 for(int i=0;i<11;i++){
  int a=A[p[i]],t=T[p[i]];
  for(int j=i+1;j<12;j++){
   if(back?p[j-1]<p[j]:p[j-1]>p[j])break;
   a|=A[p[j]];t|=T[p[j]];
   int na=pc(a),nt=pc(t);
   if(nt>3||(na>1&&nt>1))break;
   if(!na||!nt)continue;
   int h=s.h,l=s.l,hit=s.s;
   if(nt==1){
    if(a&l)continue;
    l|=a;if(na>=2)hit|=t;
   }else{
    if(a&h)continue;
    h|=a;
    if(nt==3){if(a&l)continue;l|=a;}
   }
   P q=p;reverse(q.begin()+i,q.begin()+j+1);
   send(Step{q,h,l,hit,s.m});
  }
 }
}
// Necessary residual-pair tests. p can reverse monochrome pairs but never
// contributes a target witness, so the same bounds hold in both searches.
bool viable(const Step&s,bool back){
 int avail=0,tt=0,unspent[4]={},pos[12];
 for(int i=0;i<12;i++)pos[s.q[i]]=i;
 for(int x=0;x<12;x++)for(int y=x+1;y<12;y++){
  if((pos[x]<pos[y])==back)continue;
  if(T[x]&&T[y])tt++;
  else if((A[x]&&T[y])||(A[y]&&T[x])){
   int a=A[x]|A[y],t=T[x]|T[y];
   avail|=t;unspent[__builtin_ctz(a)]++;
  }
 }
 if((s.s|avail)!=255||tt<5-s.m+4-pc(s.h))return false;
 for(int i=0;i<4;i++)assert(unspent[i]==5-s.m+2*(!(s.h&(1<<i)))+(!(s.l&(1<<i))));
 return true;
}
struct Search{
 unordered_map<U,vector<unsigned char>> cut;
 unordered_set<U> seen;
 long long front=0,back=0;
 bool overlap=false;
 vector<P> prefix,suffix;
 static int weight(const Step&s){return s.m+pc(s.h)+pc(s.l);}
 void backward(const Step&s){
  tick();if(!viable(s,true))return;
  U k=key(s.q,s.h,s.l);
  if(weight(s)>=6){
   auto&v=cut[k];for(int h:v)if((h&s.s)==s.s)return;
   v.erase(remove_if(v.begin(),v.end(),[&](int h){return (h&s.s)==h;}),v.end());
   v.push_back(s.s);return;
  }
  if(!seen.insert((k<<8)|s.s).second)return;
  auto f=[&](const Step&t){backward(t);};moves(s,true,f);
 }
 // Recover a backward path only for an accepted meet, so a survivor
 // contains the full sweep rather than merely the cut permutation.
 bool recover(const Step&s,const Step&join){
  if(weight(s)>=6){
   return s.q==join.q&&s.h==(15^join.h)&&s.l==(15^join.l)&&
          s.m==5-join.m&&(s.s|join.s)==255;
  }
  if(!viable(s,true))return false;
  bool ok=false;
  auto f=[&](const Step&t){if(!ok&&recover(t,join))ok=true;};
  moves(s,true,f);if(ok)suffix.push_back(s.q);return ok;
 }
 bool forward(const Step&s,const Step&last){
  tick();if(!viable(s,false))return false;
  int w=weight(s);
  // Total weight is 13; a backward move increases weight by at most 4.
  if(w>=4){
   auto it=cut.find(key(s.q,15^s.h,15^s.l));
   if(it!=cut.end()){
    overlap=true;
    for(int h:it->second)if((h|s.s)==255){
     assert(recover(last,s));prefix.push_back(s.q);return true;
    }
   }
  }
  if(w>=7||!seen.insert((key(s.q,s.h,s.l)<<8)|s.s).second)return false;
  bool ok=false;auto f=[&](const Step&t){if(!ok&&forward(t,last))ok=true;};
  moves(s,false,f);if(ok)prefix.push_back(s.q);return ok;
 }
 bool run(int word){
  P first,last,q;int a=0,b=0;
  for(int i=0;i<12;i++){
   first[i]=i;last[i]=11-i;
   A[i]=T[i]=0;if(word>>i&1)A[i]=1<<a++;else T[i]=1<<b++;
  }
  Step end{last,0,0,0,0};
  backward(end);back=cut.size();seen.clear();
  if(!back)return false;
  bool ok=false;auto start=[&](const P&v,int){if(!ok)ok=forward(Step{v,0,0,0,0},end);};
  blocks(first,q,0,false,false,false,0,start);
  front=seen.size();
  if(ok){
   reverse(prefix.begin(),prefix.end());prefix.insert(prefix.end(),suffix.begin(),suffix.end());
   cout<<"full allowable-sequence witness (A..L are initial slots), word "<<word<<":";
   for(auto&v:prefix){cout<<" ";for(int x:v)cout<<char('A'+x);}cout<<endl;
  }
  return ok;
 }
};
int main(){
 deadline=Clock::now()+chrono::seconds(249);vector<int> words;
 for(int w=0;w<4096;w++)if(pc(w)==4){
  int rev=0;for(int i=0;i<12;i++)rev|=((w>>i)&1)<<(11-i);
  if(w<=rev)words.push_back(w);
 }
 cout<<"five-blue-parallel initial words modulo reflection "<<words.size()<<endl;
 long long back=0,front=0;int done=0,overlap=0;
 for(int w:words){
  try{
   Search s;if(s.run(w)){cout<<"abstract survivor only, no real certificate"<<endl;return 0;}
   back+=s.back;front+=s.front;overlap+=s.overlap;done++;
   if(done%40==0)cout<<"finished "<<done<<" of "<<words.size()<<endl;
  }catch(const Cutoff&){cout<<"first unfinished word "<<w<<endl;break;}
 }
 cout<<"exhaustively UNSAT "<<done<<" remaining "<<words.size()-done
     <<" with complementary cut ignoring witness union "<<overlap
     <<" backward cut keys "<<back<<" forward interior keys "<<front<<endl;
}
'''
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    subprocess.run(["./s"],cwd=p,check=True,timeout=269)
```
