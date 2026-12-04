```python
import shutil, subprocess, tempfile
from pathlib import Path

# Peel towards the inside: in odd rounds remove the nearest surviving
# edge per left endpoint, in even rounds the nearest per right endpoint.
# Also run the opposite schedule. Round k only sees gaps >= k, so has
# n-k slots. Unused slots total exactly m_blue - binom(n-D+1,2) if an
# order avoids. The column slots of a prefix are final; the row slots
# of a suffix are final. Grow both ends and charge these disjoint losses.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
struct End{
 int len=0, w[28]{},used[2][28]{},loss[2]{};
};
struct S{
 int n=0,T,D,K,all,slack,red[12],rem[12],weights[12],order[28];
 vector<int> cliques;
 long long nodes=0,cut[4]{};
 Clock::time_point deadline;
 bool timed=false;
 bool add(End &s,int x){
   int j=s.len;
   for(int f=0;f<2;f++){
     int rowbits=(f?0xaaaa:0x5555)&all, colbits=all^rowbits, usedcol=0;
     for(int i=j-1;i>=0;i--)if(red[x]&(1<<s.w[i])){
       int free=(rowbits&~s.used[f][i])|(colbits&~usedcol);
       if(!free)return false;
       int bit=free&-free;
       if(bit&rowbits)s.used[f][i]|=bit;else usedcol|=bit;
     }
     int possible=colbits&((1<<min(j,K))-1);
     if(usedcol&~possible){cerr<<"slot error\n";exit(2);}
     s.loss[f]+=__builtin_popcount(possible^usedcol);
   }
   s.w[j]=x;s.len++;return true;
 }
 // Exact interval recurrence for both starting orientations, including on
 // a projection where the interior clique is one conservative supertype.
 bool haspath(const int *w,int m,int starMask){
   int l[28]{};
   for(int j=0;j<m;j++){
     int r=1, y=w[j];l[j]=1;
     int mask=(y==T?starMask:red[y]|(((starMask>>y)&1)<<T));
     for(int i=j-1;i>=0;i--)if(mask>>w[i]&1){
       int old=l[i];l[i]=max(old,r+1);r=max(r,old+1);
       if(l[i]>D||r>D)return true;
     }
   }
   return false;
 }
 bool projection(const End&L,const End&R){
   int w[28],k=L.len;copy(L.w,L.w+k,w);
   int present=0;
   for(int i=0;i<T;i++)if(rem[i])present|=1<<i;
   int tried[128],nt=0;
   for(int clique:cliques){
     int c=clique&present;if(!c)continue;
     bool dup=false;for(int z=0;z<nt;z++)if(tried[z]==c)dup=true;
     if(dup)continue;
     tried[nt++]=c;
     int mid=0,mask=(1<<T)-1;
     for(int q=c;q;q&=q-1){int i=__builtin_ctz(q);mid+=rem[i];mask&=red[i];}
     int m=k+mid+R.len;if(m<=D)continue;
     fill(w+k,w+k+mid,T);
     reverse_copy(R.w,R.w+R.len,w+k+mid);
     if(haspath(w,m,mask|(1<<T)))return true;
   }
   return false;
 }
 bool dfs(const End&L,const End&R){
   if((++nodes&16383)==0 && Clock::now()>deadline){timed=true;return false;}
   int p=L.len,q=R.len;
   if(p+q==n){
      copy(L.w,L.w+p,order);reverse_copy(R.w,R.w+q,order+p);
      return !haspath(order,n,0);
   }
   bool left=p==q;
   for(int x=0;x<T;x++)if(rem[x]){
     End s=left?L:R;
     if(!add(s,x)){cut[0]++;continue;}
     const End &A=left?s:L,&B=left?R:s;
     if(A.loss[0]+B.loss[1]>slack||A.loss[1]+B.loss[0]>slack){cut[1]++;continue;}
     rem[x]--;
     // Each unplaced vertex red to a given prefix row can fill at most
     // one of its remaining slots, including the already fixed suffix.
     bool bad=false;
     for(int f=0;f<2&&!bad;f++){
       int loss=A.loss[f]+B.loss[1-f];
       for(int side=0;side<2;side++){
         const End &u=side?B:A,&v=side?A:B;
         int b=(side?1-f:f)?0xaaaa:0x5555;
         for(int i=0;i<u.len;i++){
           int poss=b&((1<<min(n-1-i,K))-1);
           int need=__builtin_popcount(poss&~u.used[side?1-f:f][i]);
           if(!need)continue;
           int mask=red[u.w[i]],avail=0;
           for(int h=0;h<v.len&&avail<need;h++)avail+=(mask>>v.w[h])&1;
           for(int h=mask;h&&avail<need;h&=h-1)avail+=rem[__builtin_ctz(h)];
           loss+=max(0,need-avail);
         }
       }
       if(loss>slack)bad=true;
     }
     if(bad)cut[2]++;
     else if(projection(A,B))cut[3]++;
     else if(dfs(A,B))return true;
     rem[x]++;
     if(timed)return false;
   }
   return false;
 }
 void run(string name,double sec){
   K=D-1;all=(1<<K)-1;int blue2=0;
   for(int i=0;i<T;i++){n+=rem[i];for(int j=0;j<T;j++)if(!(red[i]>>j&1))blue2+=rem[i]*rem[j];}
   slack=blue2/2-(n-D+1)*(n-D)/2;
   for(int c=1;c<(1<<T);c++){
     bool ok=true;for(int u=c;u;u&=u-1)if(c&~red[__builtin_ctz(u)])ok=false;
     if(ok)cliques.push_back(c);
   }
   sort(cliques.begin(),cliques.end(),[&](int a,int b){
     int d=0;for(int i=0;i<T;i++)d+=rem[i]*(((a>>i)&1)-((b>>i)&1));return d>0;});
   deadline=Clock::now()+chrono::milliseconds((int)(sec*1000));
   bool yes=dfs(End(),End());
   cout<<name<<" slack="<<slack<<" "<<(yes?"WITNESS":timed?"OPEN":"EXHAUSTED")
       <<" nodes="<<nodes<<" cuts=";
   for(auto z:cut)cout<<z<<",";
   if(yes){cout<<" word:";for(int i=0;i<n;i++)cout<<" "<<order[i];
     cout<<" red masks:";for(int i=0;i<T;i++)cout<<" "<<red[i];}
   cout<<endl;
 }
};
int main(){string name;double sec;while(cin>>name>>sec){S s;cin>>s.D>>s.T;
 for(int i=0;i<s.T;i++)cin>>s.rem[i];for(int i=0;i<s.T;i++)cin>>s.red[i];s.run(name,sec);}}
'''
def job(name,t,h,D,sec):
    typ,w=[],[]
    for i,c in enumerate(t):
        k=0 if h is None else h[i]
        for m,v in enumerate((c-k,k)):
            if v: typ.append((i,m));w.append(v)
    if h is not None: typ.append((5,0));w.append(1)
    def blue(a,b):
        i,m=a;j,k=b
        return bool(k if i==5 else m) if 5 in (i,j) else (i-j)%5 in (1,4) and not(m and k)
    rm=[sum((not blue(a,b))<<j for j,b in enumerate(typ)) for a in typ]
    return " ".join(map(str,[name,sec,D,len(w),*w,*rm]))

cases=[job("seed22",(5,4,4,4,4),(5,0,2,2,0),9,22),
       job("zero22",(4,4,4,5,5),None,9,24),
       job("zero25",(5,5,5,5,5),None,10,24)]
for t,hh in [
    ((4,4,4,6,6),[(0,4,0,1,k) for k in range(1,6)]+[(0,4,0,2,2)]),
    ((4,4,5,6,5),[(0,4,0,1,k) for k in range(2,5)]+[(0,4,0,2,2)]),
    ((4,5,5,5,5),[(0,2,k,0,5) for k in (1,2)])]:
    for h in hh:
        cases.append(job("one25_"+''.join(map(str,t))+"_"+''.join(map(str,h)),t,h,10,11))
for h in [(0,0,1,1,1),(0,1,1,1,2),(0,3,0,2,4),(2,0,2,1,1)]:
    cases.append(job("one22_33366_"+''.join(map(str,h)),(3,3,3,6,6),h,9,10))
with tempfile.TemporaryDirectory() as tmp:
    cpp=Path(tmp)/"s.cpp";cpp.write_text(src)
    exe=Path(tmp)/"s"
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input="\n".join(cases)+"\n",text=True,check=True)
```
