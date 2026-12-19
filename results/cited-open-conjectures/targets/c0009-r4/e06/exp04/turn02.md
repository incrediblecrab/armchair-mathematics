```python
import os, shutil, subprocess, tempfile
from pathlib import Path

# Every cut of an avoiding word must pass a hereditary crossing-edge bound.
# If the two sides of a subrectangle have u and v vertices, peel the
# rightmost edge per row, then the leftmost edge per column, alternately.
# After D-1 rounds a surviving edge certifies a red path on D+1 vertices.
# In round 2j there are at most u-j rows; in round 2j+1 at most v-j-1
# columns. Test both initial orientations and every type subrectangle.
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Count=__uint128_t;
string dec(Count v){if(v<10)return string(1,'0'+int(v));return dec(v/10)+char('0'+int(v%10));}

struct Search {
 int T,D,N,P=1; vector<int>w,stride,rm,side,other; vector<unsigned char>ok,can;
 vector<Count>ways;
 vector<int>word,remaining; long long nodes=0,stopnodes;
 vector<int> bestword; int best=0;
 // Incremental exact path recurrence. L[i] is the maximum length starting
 // at i towards the right in [i,j]; rr is the opposite maximum starting at j.
 int lens[30][30]{};
 bool append(int j,int x){
   word[j]=x; int rr=1; lens[j+1][j]=1;
   for(int i=j-1;i>=0;i--){
      int l=lens[j][i], r=rr;
      if(rm[x]>>word[i]&1){ l=max(l,r+1); rr=max(r,lens[j][i]+1); }
      if(max(l,rr)>D)return false;
      lens[j+1][i]=l;
   }
   return true;
 }
 int dfs(int state,int j){
   if(++nodes>stopnodes)return -1;
   if(j>best){best=j;bestword.assign(word.begin(),word.begin()+j);}
   if(j==N)return 1;
   for(int x=0;x<T;x++)if(remaining[x]&&can[state+stride[x]]&&append(j,x)){
      remaining[x]--;
      int ret=dfs(state+stride[x],j+1);
      remaining[x]++;
      if(ret)return ret;
   }
   return 0;
 }
 bool bad(int orient) {
   const vector<int>& A=orient?other:side; const vector<int>& B=orient?side:other;
   int t=(D-1)/2, s=D-1-t;
   // Bound s*u+t*v-c for s row peels and t column peels.
   int c=s*(s-1)/2+t*(t+1)/2;
   int total=0; for(int a:A)total+=a;
   if(total<s || N-total<t)return false;
   int avail=0; for(int i=0;i<T;i++)if(A[i])avail|=1<<i;
   for(int X=avail;X;X=(X-1)&avail){
     int u=0, adj[12]{};
     for(int M=X;M;M&=M-1){
       int i=__builtin_ctz(M);u+=A[i];
       for(int m=rm[i];m;m&=m-1)adj[__builtin_ctz(m)]+=A[i];
     }
     if(u<s)continue;
     int surplus=c-s*u,v=0;
     for(int i=0;i<T;i++)if(adj[i]>=t){surplus+=(adj[i]-t)*B[i];v+=B[i];}
     // When fewer than t columns are selected include best negative terms
     // if necessary. Omitting that case only weakens the filter.
     if(v>=t && surplus>0)return true;
   }
   return false;
 }
 void run(string name, vector<int> weights,vector<int> masks,int d,long long lim){
   w=weights;rm=masks;D=d;T=w.size();N=0;stride.resize(T);
   for(int i=0;i<T;i++){stride[i]=P;P*=w[i]+1;N+=w[i];}
   side.resize(T);other.resize(T);ways.resize(P);ok.resize(P);can.resize(P);
   int checked=0,passed=0;
   ways[0]=1;
   for(int state=0;state<P;state++){
      for(int i=0;i<T;i++){side[i]=state/stride[i]%(w[i]+1);other[i]=w[i]-side[i];}
      if(state)for(int i=0;i<T;i++)if(side[i])ways[state]+=ways[state-stride[i]];
      if(!ways[state])continue;
      checked++;
      if(bad(0)||bad(1)){ways[state]=0;continue;}
      ok[state]=1;passed++;
   }
   can[P-1]=ok[P-1];
   for(int state=P-2;state>=0;state--)if(ok[state])
      for(int i=0;i<T;i++)if(state/stride[i]%(w[i]+1)<w[i] &&can[state+stride[i]]){can[state]=1;break;}
   cout<<name<<" weights:";for(int a:w)cout<<" "<<a;
   cout<<" checked/passed/viable states "<<checked<<"/"<<passed<<"/"<<count(can.begin(),can.end(),1)
       <<" cut-safe full words "<<dec(ways.back())<<flush;
   remaining=w;word.resize(N);stopnodes=lim;
   int ret=can[0]?dfs(0,0):0;
   cout<<" exact search "<<(ret==0?"EXHAUSTED":ret==1?"WITNESS":"INCOMPLETE")
       <<" nodes "<<nodes<<" deepest "<<best;
   if(ret==1){cout<<" word:";for(int x:bestword)cout<<" "<<x;}
   cout<<endl;
 }
};
int main(){
 int d,T;long long lim;string name;
 while(cin>>name>>d>>lim>>T){
   vector<int>w(T),rm(T);for(int&v:w)cin>>v;for(int&v:rm)cin>>v;
   Search().run(name,w,rm,d,lim);
 }
}
'''
def job(name,t,h,D,limit):
    typ=[(i,m) for i in range(5) for m in (0,1)
         if (h[i] if m else t[i]-h[i])] if h is not None else [(i,0) for i in range(5)]
    w=[(h[i] if m else t[i]-h[i]) if h is not None else t[i] for i,m in typ]
    if h is not None:
        typ.append((5,0))
        w.append(1)
    def blue(a,b):
        i,m=a; j,k=b
        if i==5 or j==5: return bool(k if i==5 else m)
        return (i-j)%5 in (1,4) and not (m and k)
    rm=[sum((not blue(a,b))<<j for j,b in enumerate(typ)) for a in typ]
    return " ".join(map(str,[name,D,limit,len(w),*w,*rm]))

cases=[
    job("seed22",(5,4,4,4,4),(5,0,2,2,0),9,15000000),
    job("zero22",(4,4,4,5,5),None,9,180000000),
    job("zero25",(5,5,5,5,5),None,10,180000000)]
for t,hh in [
    ((4,4,4,6,6),[(0,4,0,1,k) for k in range(1,6)]+[(0,4,0,2,2)]),
    ((4,4,5,6,5),[(0,4,0,1,k) for k in range(2,5)]+[(0,4,0,2,2)]),
    ((4,5,5,5,5),[(0,2,k,0,5) for k in (1,2)])]:
    for h in hh:
        cases.append(job("one25_"+''.join(map(str,t))+"_"+''.join(map(str,h)),t,h,10,3000000))

with tempfile.TemporaryDirectory() as tmp:
    cpp=Path(tmp)/"search.cpp"
    cpp.write_text(src)
    exe=Path(tmp)/"search"
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(cpp),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input="\n".join(cases)+"\n",text=True,check=True)
```
