```python
from collections import Counter
from itertools import permutations
from pathlib import Path
import random, shutil, subprocess, tempfile, time

# For a partial outside-in word, take a path of length k ending at left
# vertex i, whose previous vertex, if any, belongs to the right segment.
# For any red clique C and any remaining z in C red to i, append z,
# then every C-vertex strictly between i and z, in alternating order.
# Thus the rank of the LAST copy of z in the middle projection onto C
# is <= D-k-(number of C-vertices in the fixed left segment after i).
# Right endpoints give the analogous bound in reverse. Test simultaneous
# release times and deadlines for the copies of every type in each clique.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
const int TMAX=12,N=28;
struct End {int len=0,w[N]{},sum[N+1]{},used[2][N]{},loss[2]{},best[N]{};};
struct S {
 int T,D,n=0,K,all,slack,P=1,w[TMAX],red[TMAX],step[TMAX],rem[TMAX],out[N];
 vector<array<unsigned char,TMAX>> F; vector<int> maxcl,cl;
 long long nodes=0,reject=0;bool timed=false;Clock::time_point deadline;
 bool add(End &s,End &v,int x){
   int j=s.len;
   for(int f=0;f<2;f++){
     int rb=(f?0xaaaa:0x5555)&all,cb=all^rb,col=0;
     for(int i=j-1;i>=0;i--)if(red[x]>>s.w[i]&1){
       int free=(rb&~s.used[f][i])|(cb&~col);if(!free)return false;
       int bit=free&-free;if(bit&rb)s.used[f][i]|=bit;else col|=bit;
     }
     s.loss[f]+=__builtin_popcount((cb&((1<<min(j,K))-1))&~col);
     if(s.loss[f]+v.loss[1-f]>slack)return false;
   }
   s.w[j]=x;s.sum[j+1]=s.sum[j]+step[x];s.len++;
   int a=1,state=P-1-s.sum[j+1];
   for(int h=0;h<v.len;h++){
     int y=v.w[h];if(!(red[x]>>y&1))continue;
     int b=v.best[h],xx=b+1,yy=a+1;
     const auto &f=F[state-v.sum[h+1]];
     if(xx+f[x]>D||yy+f[y]>D)return false;
     a=max(a,xx);v.best[h]=max(b,yy);
   }
   s.best[j]=a;return true;
 }
 bool windows(const End&A,const End&B,int have,int &canL,int &canR){
   canL=canR=have;
   for(int c:maxcl){
     int live=c&have;if(!live)continue;
     int r=0;
     for(int q=live;q;q&=q-1)r+=rem[__builtin_ctz(q)];
     int u[2][TMAX];bool constrained=false;
     for(int f=0;f<2;f++){
       const End &s=f?B:A;fill(u[f],u[f]+T,r);
       int after=0;
       for(int i=s.len-1;i>=0;i--){
         int x=s.w[i],bound=D-s.best[i]-after;
         if(bound<r){
           for(int q=live&red[x];q;q&=q-1){
             int y=__builtin_ctz(q);
             if(bound<rem[y])return false;
             u[f][y]=min(u[f][y],bound);constrained=true;
           }
         }
         after+=c>>x&1;
       }
     }
     if(!constrained)continue;
     int slots[16]{},num=0;
     for(int q=live;q;q&=q-1){
       int y=__builtin_ctz(q),lo=r+1-u[1][y],hi=u[0][y];
       if(hi-lo+1<rem[y])return false;
       if(lo>1)canL&=~(1<<y);
       if(hi<r)canR&=~(1<<y);
       if(!canL||!canR)return false;
       for(int k=0;k<rem[y];k++)slots[num++]=(hi<<8)|lo;
     }
     sort(slots,slots+num);
     int unfilled=(1<<r)-1;
     for(int j=0;j<num;j++){
       int lo=slots[j]&255,hi=slots[j]>>8;
       int poss=unfilled&((1<<hi)-(1<<(lo-1)));if(!poss)return false;
       unfilled^=poss&-poss;
     }
   }
   return true;
 }
 bool path(const int *s,int m,int star){
   int l[N]{};
   for(int j=0;j<m;j++){
     int r=1,y=s[j];l[j]=1;
     int mask=(y==T?star:red[y]|(((star>>y)&1)<<T));
     for(int i=j-1;i>=0;i--)if(mask>>s[i]&1){
       int old=l[i];l[i]=max(old,r+1);r=max(r,old+1);
       if(l[i]>D||r>D)return true;
     }
   }return false;
 }
 bool projection(const End&A,const End&B,int have){
   int s[N],p=A.len,q=B.len,seen[256],ns=0;
   copy(A.w,A.w+p,s);
   for(int c0:cl){
     int c=c0&have;if(!c)continue;
     bool dup=false;for(int z=0;z<ns;z++)if(seen[z]==c){dup=true;break;}
     if(dup)continue;
     if(ns<256)seen[ns++]=c;
     int m=0,mask=(1<<T)-1;
     for(int h=c;h;h&=h-1){int i=__builtin_ctz(h);m+=rem[i];mask&=red[i];}
     if(m+p+q<=D)continue;
     fill(s+p,s+p+m,T);reverse_copy(B.w,B.w+q,s+p+m);
     if(path(s,p+q+m,mask|(1<<T)))return true;
   }return false;
 }
 bool dfs(const End&A,const End&B,int have){
   if((++nodes&2047)==0&&Clock::now()>deadline){timed=true;return false;}
   if(!have){
     copy(A.w,A.w+A.len,out);reverse_copy(B.w,B.w+B.len,out+A.len);
     return !path(out,n,0);
   }
   int canL,canR;
   if(!windows(A,B,have,canL,canR)){reject++;return false;}
   if(projection(A,B,have))return false;
   bool left=A.len==B.len;
   for(int q=left?canL:canR;q;q&=q-1){
     int x=__builtin_ctz(q);End u=A,v=B;
     if(!(left?add(u,v,x):add(v,u,x)))continue;
     --rem[x];if(dfs(u,v,rem[x]?have:have^(1<<x)))return true;
     rem[x]++;if(timed)return false;
   }return false;
 }
 void run(string name,double sec){
   int b2=0;for(int i=0;i<T;i++){
     step[i]=P;P*=w[i]+1;rem[i]=w[i];n+=w[i];
     for(int j=0;j<T;j++)if(!(red[i]>>j&1))b2+=w[i]*w[j];
   }
   K=D-1;all=(1<<K)-1;slack=b2/2-(n-D+1)*(n-D)/2;
   vector<pair<int,int>> ranked;
   for(int c=1;c<(1<<T);c++){
     int mask=(1<<T)-1,total=0;
     for(int h=c;h;h&=h-1){int i=__builtin_ctz(h);mask&=red[i];total+=w[i];}
     if(!(c&~mask)){ranked.push_back({-total,c});}
   }
   sort(ranked.begin(),ranked.end());
   for(auto [b,c]:ranked){
     cl.push_back(c);bool maximal=true;for(int d:maxcl)if(!(c&~d))maximal=false;
     if(maximal)maxcl.push_back(c);
     if(-b>D){cout<<name<<" DONE 0 0"<<endl;return;}
   }
   if(slack<0){cout<<name<<" DONE 0 0"<<endl;return;}
   F.resize(P);
   for(int s=1;s<P;s++){
     auto &row=F[s];row.fill(255);
     for(int y=0;y<T;y++)if(s/step[y]%(w[y]+1)){
       const auto &old=F[s-step[y]];int add=old[y]+1;
       for(int x=0;x<T;x++)
         row[x]=min<int>(row[x],max<int>(old[x],(red[x]>>y&1)?add:0));
     }
   }
   deadline=Clock::now()+chrono::milliseconds(int(sec*1000));
   bool yes=dfs(End(),End(),(1<<T)-1);
   cout<<name<<" "<<(yes?"WITNESS":timed?"OPEN":"DONE")<<" "<<nodes<<" "<<reject;
   if(yes)for(int i=0;i<n;i++)cout<<" "<<out[i];cout<<endl;
 }
};
int main(){string name;double sec;while(cin>>name>>sec){S s;cin>>s.D>>s.T;
 for(int i=0;i<s.T;i++)cin>>s.w[i];for(int i=0;i<s.T;i++)cin>>s.red[i];s.run(name,sec);}}
'''
todo={
'33366':'01113 01114 02113 03012 03013 03014 03022 03023',
'33465':'''00112 00113 00211 00212 01111 01112 01113 01114 01130
02111 02112 02113 02114 03011 03012 03013 03014 03021 03022 03023
03031 03032 10021 10031 10041 10111 10211 10311 11011 11021 11031
11041 11102 11103 11120 11130 11140 11202 11203 12021 12031 12041
20111 20211 20311 21120 21130 21140 30220''',
'34455':'02105 04011 04012 04013 04014 04021 04022 04023 04031 04032 04041',
'34554':'02104 02204 03104 30220 30230',
'44445':'04021 04022'}
def quotient(t,h):
    typ,w=[],[]
    for i,(a,b) in enumerate(zip(map(int,t),map(int,h))):
        for f,z in enumerate((a-b,b)):
            if z:typ.append((i,f));w.append(z)
    typ.append((5,0));w.append(1)
    def blue(a,b):
        i,m=a;j,k=b
        return (k if i==5 else m) if 5 in (i,j) else (i-j)%5 in (1,4) and not(m and k)
    return w,[sum((not blue(a,b))<<j for j,b in enumerate(typ)) for a in typ]
def line(name,sec,D,w,rr):
    return ' '.join(map(str,[name,sec,D,len(w),*w,*rr]))
from itertools import combinations
def certificate(word,rr,a):
    p=[i//2 if i%2==0 else a-1-i//2 for i in range(a)]
    def copies(q):
        E=list(zip(q,q[1:]))
        return sum(all(rr[w[i]]>>w[j]&1 for i,j in E) for w in combinations(word,a))
    return (copies(p),copies([a-1-i for i in p]),
            sum(not(rr[x]>>y&1 or rr[y]>>z&1 or rr[z]>>x&1)
                for x,y,z in combinations(word,3)))
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"s.cpp";f.write_text(src);exe=Path(tmp)/"s"
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
    def run(lines):
        return subprocess.run([str(exe)],input='\n'.join(lines)+'\n',text=True,
                              stdout=subprocess.PIPE,check=True).stdout.splitlines()
    # Independent exhaustive check on small weighted type graphs, comparing
    # both positive and negative answers against literal sorted subsets.
    rng=random.Random(741)
    tests=[];expect={}
    for i in range(28):
        t=rng.randrange(3,5);w=[rng.randrange(1,3) for _ in range(t)]
        n=sum(w);D=rng.randrange(2,n)
        rr=[1<<j for j in range(t)]
        for x,y in combinations(range(t),2):
            if rng.randrange(2):rr[x]|=1<<y;rr[y]|=1<<x
        name="test"+str(i)
        letters=tuple(j for j in range(t) for _ in range(w[j]))
        expect[name]=any(certificate(v,rr,D+1)[:2]==(0,0) for v in set(permutations(letters)))
        tests.append(line(name,5,D,w,rr))
    for result in run(tests):
        k,s,*_=result.split()
        assert (s=="WITNESS")==expect[k] and s!="OPEN",(result,expect[k])
    print("literal-subset cross-check",Counter(expect.values()),flush=True)
    jobs={t+"_"+h:quotient(t,h) for t,hs in todo.items() for h in hs.split()}
    print("outstanding one-exception order families",len(jobs),flush=True)
    status={};start=time.monotonic()
    def stage(names,seconds):
        for result in run([line(k,seconds,9,*jobs[k]) for k in names]):
            k,s,nodes,rej,*word=result.split();status[k]=s
            if s=="WITNESS":
                word=list(map(int,word))
                print("WITNESS",k,"weights,red masks",jobs[k],"word",word,
                      "certificate",certificate(word,jobs[k][1],10),flush=True)
    stage(jobs,2.65)
    print("first pass",Counter(status.values()),"seconds",round(time.monotonic()-start,2),flush=True)
    pending=[k for k in jobs if status[k]=="OPEN"]
    if pending:
        sec=min(25,(275-(time.monotonic()-start))/len(pending))
        if sec>2.65:stage(pending,sec)
    print("this run",Counter(status.values()),"unresolved",[k for k in jobs if status[k]=="OPEN"])
```
