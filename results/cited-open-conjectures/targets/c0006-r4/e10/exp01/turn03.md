```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;

int m,n,t,slack,limitdepth,capcounts[8],leftw[41],rightw[41];
int leftcnt[41][8],rightcnt[41][8],leftq[41][32],rightq[41][32];
int masks[32],qtotal[32],nq,withtype[8][32],numwith[8];
int refl[8]={1,0,4,3,2,6,5,7};
bool red[8][8],timed=false,hit=false;
uint64_t nodes[42],prunes[4],leaves=0;
chrono::steady_clock::time_point deadline;

int exact(const int *w) {
    int col[41],ans=0;fill(col,col+n,-1);
    for(int i=0;i<n;i++){
        int row=0;
        for(int j=n-1;j>i;j--)if(!red[w[i]][w[j]]){
            if(row>col[j])col[j]=row+1,ans=max(ans,col[j]);
            else row=col[j]+1,ans=max(ans,row);
        }
    }
    return ans+1;
}

// All remaining members of a blue clique containing the terminal type can
// follow this edge, regardless of the order of the unplaced vertices.
inline bool forced(int terminal,int i,int j,int edges){
    if(edges<=0)return false;
    for(int h=0;h<numwith[terminal];h++){
        int q=withtype[terminal][h];
        if(edges+1+qtotal[q]-leftq[i][q]-rightq[j][q]>=t)return true;
    }
    return false;
}
using A=array<int,41>;
void dfs(int l,int r,const A&rows,const A&cols,int loss,bool canonical) {
    int d=l+r;
    nodes[d]++;
    if((nodes[d]&32767)==0 && chrono::steady_clock::now()>=deadline){timed=true;return;}
    if(d==n){
        int w[41];
        for(int i=0;i<l;i++)w[i]=leftw[i];
        for(int j=0;j<r;j++)w[n-j-1]=rightw[j];
        int longest=exact(w);
        leaves++;
        if(longest<t){
            printf("HIT m=%d longest=%d word=",m,longest);
            for(int i=0;i<n;i++)printf("%d",w[i]);
            puts("");fflush(stdout);hit=true;
        }
        return;
    }
    if(d==limitdepth){leaves++;return;}
    bool L=(l==r);
    int h=L?l:r;
    auto cnt=L?leftcnt:rightcnt;
    auto qs=L?leftq:rightq;
    for(int a=0;a<8;a++){
        if(timed||hit)return;
        if(leftcnt[l][a]+rightcnt[r][a]>=capcounts[a])continue;
        if(canonical && a>refl[a])continue;
        int local=0;
        for(int z=0;z<8;z++)if(!red[a][z])local+=cnt[h][z];
        // New prefix column (resp. suffix row) has at most local blue edges.
        int capacity=min({m,h,L?n-h:n-h-1});
        int cost=loss+max(0,capacity-local);
        if(cost>slack){prunes[0]++;continue;}
        memcpy(cnt[h+1],cnt[h],sizeof(leftcnt[0]));cnt[h+1][a]++;
        for(int q=0;q<nq;q++)qs[h+1][q]=qs[h][q]+((masks[q]>>a)&1);
        A row=rows,col=cols;
        if(L)leftw[l]=a,row[l]=0;
        else rightw[r]=a,col[r]=-1;
        bool fail=false;
        for(int k=0;k<(L?r:l);k++){
            int i=L?l:k,j=L?k:r;
            int u=leftw[i],v=rightw[j];
            if(red[u][v])continue;
            int e=col[j]+1,o=row[i]+1;
            // Each jump over an intervening label permanently misses that
            // row/column slot. These slots are disjoint from the local losses.
            if(max(e,o)>=t-1){prunes[1]++;fail=true;break;}
            cost+=(abs(row[i]-col[j])-1)/2;
            if(cost>slack){prunes[2]++;fail=true;break;}
            if(forced(v,i+1,j+1,o)||forced(u,i+1,j+1,e)){
                prunes[3]++;fail=true;break;
            }
            if(e>o)row[i]=e;else col[j]=o;
        }
        if(!fail)dfs(l+int(L),r+int(!L),row,col,cost,canonical&&a==refl[a]);
    }
}
int main(int argc,char**argv){
    m=atoi(argv[1]);n=5*m+3;t=2*m+2;
    limitdepth=argc>3?atoi(argv[3]):n;
    for(int i=0;i<8;i++)capcounts[i]=(i<5)?m:1;
    for(int a=0;a<8;a++)for(int b=0;b<8;b++){
        int k=(a%5-b%5+5)%5;
        bool v=(k==1||k==4)&&!(min(a,b)==5&&max(a,b)==6);
        if(max(a,b)==7){int c=min(a,b);v=c==3||c==5||c==6;}
        red[a][b]=v;
    }
    bool cl[256]={};
    for(int s=1;s<256;s++){
        cl[s]=true;
        for(int a=0;a<8;a++)for(int b=0;b<a;b++)
            if((s>>a&1)&&(s>>b&1)&&red[a][b])cl[s]=false;
    }
    for(int s=1;s<256;s++)if(cl[s]){
        bool maximal=true;
        for(int a=0;a<8;a++)if(!(s>>a&1)&&cl[s|1<<a])maximal=false;
        if(!maximal)continue;
        int q=nq++;masks[q]=s;
        for(int a=0;a<8;a++)if(s>>a&1){
            withtype[a][numwith[a]++]=q;qtotal[q]+=capcounts[a];
        }
    }
    int blue=n*(n-1)/2-(5*m*m+5*m+2);
    slack=0;for(int e=1;e<=t-2;e++)slack+=n-e;slack-=blue;
    deadline=chrono::steady_clock::now()+chrono::seconds(atoi(argv[2]));
    A R{},C{};C.fill(-1);
    dfs(0,0,R,C,0,true);
    printf("m=%d slack=%d timedout=%d hit=%d leaves=%llu nodes by depth:\n",
           m,slack,timed,hit,(unsigned long long)leaves);
    for(int d=0;d<=n;d++)printf("%llu ",(unsigned long long)nodes[d]);
    printf("\npruned local, path, skipped slots, clique extension: ");
    for(auto x:prunes)printf("%llu ",(unsigned long long)x);
    puts("");return 0;
}
'''
folder = Path(tempfile.mkdtemp(prefix="marked-order-dfs-"))
cpp, exe = folder/"search.cpp", folder/"search"
cpp.write_text(src)
cc = next(shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x))
subprocess.run([cc,"-std=c++17","-O3",str(cpp),"-o",str(exe)],check=True)
print("search directory:",folder,flush=True)
for m in (6,7):
    subprocess.run([str(exe),str(m),"115"],check=True)
```
