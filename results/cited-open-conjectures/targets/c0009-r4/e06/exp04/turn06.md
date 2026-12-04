```python
from itertools import product, combinations
from collections import defaultdict, Counter
from math import comb
from pathlib import Path
import tempfile, subprocess, shutil
import networkx as nx

# All maximal order families at 22 with at most one exception. In addition
# to slot losses, compute a guaranteed extension length F(S,x) for each
# remaining multiset S, with last path vertex of type x. Whichever vertex
# y is at the required extreme, skip it or (if red) take it and switch
# extremes. This lower bound does not require the word to have few runs.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
const int M=12,N=28;
struct End{int len=0,w[N]{},sum[N+1]{},used[2][N]{},loss[2]{},best[N]{};};
struct S{
 int n=0,T,D,K,all,slack,red[M],rem[M],w[M],step[M],P=1,out[N];
 vector<array<unsigned char,M>> F; vector<pair<int,int>> cl;
 long long nodes=0;bool timed=false;Clock::time_point end;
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
   int a=1,S0=P-1-s.sum[j+1];
   for(int h=0;h<v.len;h++){
     int y=v.w[h];
     if(!(red[x]>>y&1))continue;
     int b=v.best[h],xx=b+1,yy=a+1;
     const auto &f=F[S0-v.sum[h+1]];
     if(xx+f[x]>D||yy+f[y]>D)return false;
     a=max(a,xx);v.best[h]=max(b,yy);
   }
   s.best[j]=a;return true;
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
   }
   return false;
 }
 bool proj(const End&A,const End&B){
   int s[N],p=A.len,q=B.len,have=0;
   copy(A.w,A.w+p,s);
   for(int i=0;i<T;i++)if(rem[i])have|=1<<i;
   int tried[1<<M],nt=0;
   for(auto [c0,m0]:cl){
     int c=c0&have;if(!c)continue;
     // Intersecting with have only weakens the cached star mask; duplicates
     // may be skipped only with the same effective mask, so recompute it.
     bool rep=false;for(int z=0;z<nt;z++)if(tried[z]==c){rep=true;break;}
     if(rep)continue;
     tried[nt++]=c;
     int m=0,mask=(1<<T)-1;
     for(int h=c;h;h&=h-1){int i=__builtin_ctz(h);m+=rem[i];mask&=red[i];}
     if(m+p+q<=D)continue;
     fill(s+p,s+p+m,T);reverse_copy(B.w,B.w+q,s+p+m);
     if(path(s,p+q+m,mask|(1<<T)))return true;
   }
   return false;
 }
 bool dfs(const End&A,const End&B){
   if((++nodes&2047)==0&&Clock::now()>end){timed=true;return false;}
   if(A.len+B.len==n){
     copy(A.w,A.w+A.len,out);reverse_copy(B.w,B.w+B.len,out+A.len);
     return !path(out,n,0);
   }
   bool left=A.len==B.len;
   for(int x=0;x<T;x++)if(rem[x]){
     End u=A,v=B;
     if(!(left?add(u,v,x):add(v,u,x)))continue;
     rem[x]--;
     if(!proj(u,v)&&dfs(u,v))return true;
     rem[x]++;if(timed)return false;
   }
   return false;
 }
 void run(string name,double sec){
   int b2=0;for(int i=0;i<T;i++){
     step[i]=P;P*=w[i]+1;rem[i]=w[i];n+=w[i];
     for(int j=0;j<T;j++)if(!(red[i]>>j&1))b2+=w[i]*w[j];
   }
   K=D-1;all=(1<<K)-1;slack=b2/2-(n-D+1)*(n-D)/2;
   for(int c=1;c<(1<<T);c++){
     int mask=(1<<T)-1,total=0;
     for(int h=c;h;h&=h-1){int i=__builtin_ctz(h);mask&=red[i];total+=w[i];}
     if(!(c&~mask))cl.push_back({c,total});
   }
   sort(cl.begin(),cl.end(),[](auto a,auto b){return a.second>b.second;});
   F.resize(P);
   for(int s=1;s<P;s++){
     auto &row=F[s];row.fill(255);
     for(int y=0;y<T;y++)if(s/step[y]%(w[y]+1)){
       const auto &old=F[s-step[y]];int add=old[y]+1;
       for(int x=0;x<T;x++)
         row[x]=min<int>(row[x],max<int>(old[x],(red[x]>>y&1)?add:0));
     }
   }
   end=Clock::now()+chrono::milliseconds(int(sec*1000));
   bool yes=dfs(End(),End());
   cout<<name<<" "<<(yes?"WITNESS":timed?"OPEN":"DONE")<<" "<<nodes;
   if(yes){for(int i=0;i<n;i++)cout<<" "<<out[i];}cout<<endl;
 }
};
int main(){string name;double sec;while(cin>>name>>sec){S s;cin>>s.D>>s.T;
 for(int i=0;i<s.T;i++)cin>>s.w[i];for(int i=0;i<s.T;i++)cin>>s.red[i];s.run(name,sec);}}
'''
P=[tuple((r+d*i)%5 for i in range(5)) for d in (-1,1) for r in range(5)]
def signatures():
    seen=defaultdict(list)
    for e in (0,1):
        for cuts in combinations(range(1,22-e),4):
            t=tuple(y-x for x,y in zip((0,)+cuts,cuts+(22-e,)))
            if any(t[i]+t[(i+2)%5]>9 for i in range(5)):continue
            if t!=min(tuple(t[i] for i in p) for p in P):continue
            stab=[p for p in P if tuple(t[i] for i in p)==t]
            for h in (product(*(range(s+1) for s in t)) if e else [(0,)*5]):
                if h!=min(tuple(h[i] for i in p) for p in stab):continue
                full=[i for i in range(5) if h[i]==t[i]]
                if len(full)>1 or (full and (h[(full[0]-1)%5] or h[(full[0]+1)%5])):continue
                m=sum(t[i]*t[(i+1)%5]-h[i]*h[(i+1)%5]+h[i] for i in range(5))
                if m<91:continue
                typ=[];w=[]
                for i in range(5):
                    for z,c in enumerate((t[i]-h[i],h[i])):
                        if c:typ.append((i,z));w.append(c)
                if e:typ.append((5,0));w.append(1)
                H=nx.Graph()
                H.add_nodes_from(range(len(w)))
                for i,(u,f) in enumerate(typ):
                    for j,(v,g) in enumerate(typ[:i]):
                        if (g if u==5 else (u-v)%5 in (1,4) and not(f and g)):
                            H.add_edge(i,j)
                if any(not(H[u].keys() & H[v].keys()) for u,v in nx.non_edges(H)):continue
                if any(sum(w[i] for i in c)>9 for c in nx.find_cliques(nx.complement(H))):continue
                parts=defaultdict(list)
                for i in H:parts[frozenset(H[i])].append(i)
                groups=list(parts.values());Q=nx.Graph()
                for i,g in enumerate(groups):
                    Q.add_node(i,w=sum(w[v] for v in g))
                    for j in range(i):
                        if H.has_edge(g[0],groups[j][0]):Q.add_edge(i,j)
                key=m,tuple(sorted((Q.degree(i),Q.nodes[i]['w']) for i in Q))
                if any(nx.is_isomorphic(Q,J,node_match=lambda a,b:a['w']==b['w']) for J in seen[key]):continue
                seen[key].append(Q)
                ww=[Q.nodes[i]['w'] for i in Q]
                rr=[sum((not Q.has_edge(i,j))<<j for j in Q) for i in Q]
                yield e,t,h,m,ww,rr

def cert(word,rr,a):
    p=[i//2 if i%2==0 else a-1-i//2 for i in range(a)]
    def count(q):
        return sum(all(rr[w[i]]>>w[j]&1 for i,j in zip(q,q[1:]))
                   for w in combinations(word,a))
    return (count(p),count([a-1-i for i in p]),
            sum(not(rr[x]>>y&1 or rr[y]>>z&1 or rr[z]>>x&1)
                for x,y,z in combinations(word,3)))

with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"s.cpp";f.write_text(src);exe=Path(tmp)/"s"
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
    jobs=list(signatures())
    assert Counter(j[0] for j in jobs)=={0:1,1:151}
    records={}
    def run(ids,sec):
        lines=[" ".join(map(str,[i,sec,9,len(jobs[i][4]),*jobs[i][4],*jobs[i][5]])) for i in ids]
        res=subprocess.run([str(exe)],input="\n".join(lines)+"\n",text=True,
                           stdout=subprocess.PIPE,check=True)
        for line in res.stdout.splitlines():
            i,status,nodes,*word=line.split();i=int(i)
            records[i]=status,int(nodes)
            if status=="WITNESS":
                word=list(map(int,word))
                print("WITNESS",jobs[i],word,cert(word,jobs[i][5],10),flush=True)
    import time
    start=time.monotonic()
    run(range(len(jobs)),1.28)
    print("first pass",Counter(v[0] for v in records.values()),"seconds",round(time.monotonic()-start,2),flush=True)
    opened=[i for i in records if records[i][0]=="OPEN"]
    if opened and time.monotonic()-start<246:
        sec=min(15,(260-(time.monotonic()-start))/len(opened))
        if sec>1.3:run(opened,sec)
    print("by e,blue edges,status:",sorted(Counter((jobs[i][0],jobs[i][3],v[0])
                                                   for i,v in records.items()).items()))
    print("unresolved (t,h):",[(jobs[i][1],jobs[i][2]) for i,v in records.items() if v[0]=="OPEN"])
```
