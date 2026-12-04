```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="ord413_", dir=".")).resolve()
print("Workspace:", work, flush=True)
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int n,t,T,rem[31],initial[31],w[31],B[31][31],word[31],rr[31],rowcap[31],colcap[31];
unsigned red[31];
struct Q{unsigned mask; int used=0, seq[31]={};};
vector<Q> qs;
int slack,limitms;
long long nodes,cut[8],depth[31];
Clock::time_point deadline;

bool cliqueOK(int p,int x){
    // For every fully specified 12-clique plus one outsider, the two
    // potential path neighbours have ranks summing with its rank to 14 or 15.
    for(const Q &q:qs){
        int u=q.used;
        if(!(q.mask>>x&1)){
            if(u>=7){
                int a=13-u,b=14-u;
                if((a<1||B[x][q.seq[a]]) && (b>12||B[x][q.seq[b]]))return false;
            }
        }else{
            int h=u+1;
            if(h<7)continue;
            int k=0;
            for(int i=0;i<p;++i){
                int y=word[i];
                if(q.mask>>y&1){++k;continue;}
                if(k>6)continue;
                int a=k==6?7:12-k,b=k==6?7:min(12,13-k);
                if(h==b && B[y][x] && (a==b||B[y][q.seq[a]]))return false;
            }
        }
    }
    return true;
}
bool visit(int p,int lost,unsigned support,unsigned common){
    ++nodes;++depth[p];
    if((nodes&32767)==0 && Clock::now()>=deadline)throw 1;
    if(p==n)return true;
    int tailblue[31]={};
    for(int x=0;x<t;++x)for(int y=0;y<t;++y)if(B[x][y])tailblue[x]+=rem[y];
    for(int x=0;x<t;++x)if(rem[x]){
        unsigned S=support|(1u<<x), C=common&red[x];
        bool fail=false;
        for(auto &q:qs)if(!(S&q.mask)&&!(C&q.mask)){fail=true;break;}
        if(fail){++cut[0];continue;}
        if(!cliqueOK(p,x)){++cut[1];continue;}
        int c=0,ed[31],ne=0;
        // Exact inside-out edge peeling. Earlier columns and lower rows of
        // this column have already claimed their respective deletion slots.
        for(int i=p-1;i>=0;--i)if(B[word[i]][x]){
            if(c<=rr[i])++c;
            else{
                if(rr[i]==(T-2)/2){fail=true;break;}
                ed[ne++]=i;
                ++rr[i];
            }
        }
        int loss=lost+colcap[p]-c;
        if(fail){++cut[2];}
        else if(loss>slack){++cut[3];}
        else{
            word[p]=x;rr[p]=0;
            int need=loss;
            for(int i=0;i<=p;++i)
                need+=max(0,rowcap[i]-rr[i]-tailblue[word[i]]+B[word[i]][x]);
            if(need>slack){++cut[4];}
            else{
                for(auto &q:qs)if(q.mask>>x&1)q.seq[++q.used]=x;
                --rem[x];
                if(visit(p+1,loss,S,C))return true;
                ++rem[x];
                for(auto &q:qs)if(q.mask>>x&1)--q.used;
            }
        }
        while(ne)--rr[ed[--ne]];
    }
    return false;
}
int main(int argc,char**argv){
    limitms=stoi(argv[1]);
    while(cin>>t>>T){
        n=0;
        for(int i=0;i<t;++i){cin>>initial[i];n+=initial[i];rem[i]=initial[i];red[i]=0;}
        string b;cin>>b;
        int k=0,E=0;
        for(int i=0;i<t;++i){
            B[i][i]=1;
            for(int j=0;j<i;++j){
                B[i][j]=B[j][i]=b[k++]=='0';
                if(!B[i][j]){
                    red[i]|=1u<<j;red[j]|=1u<<i;E+=initial[i]*initial[j];
                }
            }
        }
        qs.clear();
        if(T==13)for(unsigned s=1;s<(1u<<t);++s){
            int z=0;bool ok=true;
            for(int i=0;i<t;++i)if(s>>i&1){
                z+=initial[i];if(red[i]&s)ok=false;
            }
            if(ok&&z>=T){cout<<"blue clique already too big\n";return 2;}
            if(ok&&z==12){Q q;q.mask=s;qs.push_back(q);}
        }
        int slots=0;
        for(int p=0;p<n;++p){
            rr[p]=0;
            colcap[p]=min((T-1)/2,(p+1)/2);
            rowcap[p]=min((T-2)/2,(n-1-p)/2);
            slots+=colcap[p]+rowcap[p];
        }
        slack=slots-(n*(n-1)/2-E);
        nodes=0;fill(cut,cut+8,0);fill(depth,depth+31,0);
        deadline=Clock::now()+chrono::milliseconds(limitms);
        bool done=true,found=false;
        try{if(slack>=0)found=visit(0,0,0,(1u<<t)-1);}
        catch(int){done=false;}
        for(int i=0;i<t;++i)cout<<initial[i]<<",";
        cout<<" e="<<E<<" slack="<<slack<<" cliques="<<qs.size()
            <<" status="<<(found?"SAT":done?"UNSAT":"partial")<<" nodes="<<nodes
            <<" deepest="<<(find_if(depth,depth+n+1,[](long long x){return !x;})-depth-1)
            <<" cuts(prefix,clique+1,path,col,row)=";
        for(int i=0;i<5;++i)cout<<cut[i]<<",";
        if(found){cout<<" word=";for(int i=0;i<n;++i)cout<<word[i]<<",";}
        cout<<endl;
    }
}
"""
(work/"order.cpp").write_text(src)
exe = work/"order"
subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                str(work/"order.cpp"), "-o", str(exe)], check=True)
bits = "1100100000001111001100110100"
weights = [
    (4,2,4,2,6,a,b,12-a-b)
    for b in (4,5,6) for a in range(6,0,-1)
    if 1 <= 12-a-b <= 6 and
       (b!=5 or a<=5) and (b!=6 or a<=3)
]
weights += [(4,2,4,3,5,5,5,2),(4,2,4,4,4,5,5,2)]
assert len(weights)==15
def encode(w, b=bits):
    return f"{len(w)} 13 {' '.join(map(str,w))} {b}\n"
(work/"dense.in").write_text("".join(encode(w) for w in weights))

# Also find a 29-vertex positive control, with exactly the same pruning.
word="30303030304404444411221122121"
pairs={"02","04","13","14","23"}
b="".join(str(int(f"{j}{i}" in pairs)) for i in range(5) for j in range(i))
ctrl=encode([word.count(str(i)) for i in range(5)], b)
def independent_check(line, b, t):
    w=[int(x) for x in line.split(" word=")[1].strip(",").split(",")]
    def red(i,j):
        i,j=sorted((w[i],w[j]))
        return i!=j and b[j*(j-1)//2+i]=="1"
    n=len(w)
    tri=sum(red(i,j) and red(i,k) and red(j,k)
            for k in range(n) for j in range(k) for i in range(j))
    L=R={(i,j):int(not red(i,j)) for j in range(n) for i in range(j)}
    for _ in range(3,14):
        L,R=({(i,j):sum(R[h,j] for h in range(i+1,j)) if not red(i,j) else 0
              for i,j in L},
             {(i,j):sum(L[i,h] for h in range(i+1,j)) if not red(i,j) else 0
              for i,j in R})
    print("Independent counts: n, red triangles, sum L13 =",n,tri,sum(L.values()),
          flush=True)
    assert tri==sum(L.values())==0
    if n==30:
        print("Red edge set (1-based):",[(i+1,j+1) for j in range(n)
                                          for i in range(j) if red(i,j)],flush=True)
for inp,bb,t,ms in [(ctrl,b,5,8000),((work/"dense.in").read_text(),bits,8,15300)]:
    proc=subprocess.run([str(exe),str(ms)],input=inp,text=True,capture_output=True,check=True)
    for line in proc.stdout.splitlines():
        print(line,flush=True)
        if "status=SAT " in line:
            independent_check(line,bb,t)
```
