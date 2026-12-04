```python
from pathlib import Path
import tempfile, subprocess, shutil

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using A=array<int,40>;
using Clock=chrono::steady_clock;
int m,n,t,slack,cap[8],stepv[8],sz,full;
int refl[]={1,0,4,3,2,6,5,7};
bool red[8][8];
struct State {
    unsigned char c[8],blue[8],cost[8],depth;
    int f=500,g=500;
    bool ok=true;
};
vector<State> st;
vector<pair<int,int>> rectangles;
vector<int> qm[8];
int qw[256],pw[41][256],sw[41][256];
int wt(const State&s,int mask){
    int r=0;for(int a=0;a<8;a++)if(mask>>a&1)r+=s.c[a];return r;
}
int leftword[40],rightword[40],word[40];
int dc(int i){return min({m,i,n-i});}
int dr(int i){return min({m,i,n-i-1});}
struct EP{
    int rank,remain,miss;
};
using E=array<EP,40>;
uint64_t nodes[41],pruned[5],calls;
bool timeout=false,hit=false;
Clock::time_point deadline;

bool clique(int a,int i,int j,int edges){
    if(edges<=0)return false;
    for(int q:qm[a])
        if(edges+1+qw[q]-pw[i][q]-sw[j][q]>=t)return true;
    return false;
}
int verify(){
    uint64_t D[40][40]={};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
        D[i][j]=!red[word[i]][word[j]];
    for(int k=3;k<=t;k++){
        uint64_t sum=0;
        if(k%2){
            for(int j=1;j<n;j++){
                uint64_t p=0;
                for(int i=0;i<j;i++){
                    auto x=D[i][j];D[i][j]=red[word[i]][word[j]]?0:p;
                    sum+=D[i][j];p+=x;
                }
            }
        }else for(int i=0;i<n;i++){
            uint64_t p=0;
            for(int j=n-1;j>i;j--){
                auto x=D[i][j];D[i][j]=red[word[i]][word[j]]?0:p;
                sum+=D[i][j];p+=x;
            }
        }
        if(!sum)return k-1;
    }
    return t;
}

// Number of slots lost at an endpoint = holes below current rank plus
// a shortage if the remaining incident blue edges cannot fill higher ranks.
int upd(EP &v,int rank,int capacity,bool assigned,bool right){
    int prior=v.miss+max(0,capacity-(v.rank+int(right))/2-v.remain);
    v.remain--;
    if(assigned){
        v.miss+=(rank-v.rank)/2-1;
        v.rank=rank;
    }
    return v.miss+max(0,capacity-(v.rank+int(right))/2-v.remain)-prior;
}

void dfs(int l,int r,int P,int S,const E& rows,const E& cols,int loss,bool sym){
    int d=l+r;
    nodes[d]++;
    if((++calls&16383)==0 && Clock::now()>=deadline){timeout=true;return;}
    if(d==n){
        for(int i=0;i<l;i++)word[i]=leftword[i];
        for(int j=0;j<r;j++)word[n-1-j]=rightword[j];
        int longest=verify();
        if(longest<t){
            printf("HIT: m=%d longest=%d word=",m,longest);
            for(int i=0;i<n;i++)printf("%d",word[i]);
            puts("");fflush(stdout);hit=true;
        }
        return;
    }
    bool L=l==r;
    for(int a=0;a<8;a++){
        if(hit||timeout)return;
        if(st[P].c[a]+st[S].c[a]>=cap[a]||(sym&&a>refl[a]))continue;
        int p=P+(L?stepv[a]:0),s=S+(L?0:stepv[a]);
        int b=full-s;
        if(!st[p].ok||!st[b].ok||st[p].f+st[p].g>slack||
           st[b].f+st[b].g>slack){pruned[0]++;continue;}
        int c=loss+st[L?P:b].cost[a];
        // Lower bounds on the sum of local losses on the as-yet-unplaced middle.
        int residual=max({0,st[b].f-st[p].f,st[p].g-st[b].g});
        if(c+residual>slack){pruned[1]++;continue;}
        E nr=rows,nc=cols;
        if(L){
            leftword[l]=a;
            nr[l]={0,st[full-p].blue[a],0};
            for(int q=1;q<256;q++)if(qw[q])
                pw[l+1][q]=pw[l][q]+((q>>a)&1);
        }else{
            rightword[r]=a;
            nc[r]={-1,st[b].blue[a],0};
            for(int q=1;q<256;q++)if(qw[q])
                sw[r+1][q]=sw[r][q]+((q>>a)&1);
        }
        bool fail=false;
        for(int h=0;h<(L?r:l);h++){
            int i=L?l:h,j=L?h:r;
            int u=leftword[i],v=rightword[j];
            if(red[u][v])continue;
            int even=nc[j].rank+1,odd=nr[i].rank+1;
            if(max(odd,even)>=t-1){pruned[2]++;fail=true;break;}
            c+=upd(nr[i],even,dr(i),even>odd,false);
            c+=upd(nc[j],odd,dc(n-1-j),odd>even,true);
            if(c+residual>slack){pruned[3]++;fail=true;break;}
            if(clique(v,i+1,j+1,odd)||clique(u,i+1,j+1,even)){
                pruned[4]++;fail=true;break;
            }
        }
        if(!fail)dfs(l+L,r+!L,p,s,nr,nc,c,sym&&a==refl[a]);
    }
}
int main(int argc,char**argv){
    m=atoi(argv[1]);n=5*m+3;t=2*m+2;
    int BM[8]={};
    for(int a=0;a<8;a++)for(int b=0;b<8;b++){
        int k=(a%5-b%5+5)%5;
        bool v=(k==1||k==4)&&!(min(a,b)==5&&max(a,b)==6);
        if(max(a,b)==7){int c=min(a,b);v=c==3||c==5||c==6;}
        red[a][b]=v;if(!v)BM[a]|=1<<b;
    }
    auto common=[&](int mask){
        int s=255;
        for(int a=0;a<8;a++)if(mask>>a&1)s&=BM[a];
        return s;
    };
    sz=1;for(int a=0;a<8;a++){cap[a]=a<5?m:1;stepv[a]=sz;sz*=cap[a]+1;}
    full=sz-1;st.resize(sz);
    for(int s=1;s<256;s++){
        int b=common(s);
        if(b&&common(b)==s)rectangles.emplace_back(s,b);
        if(s==b)for(int a=0;a<8;a++)if(s>>a&1){
            qm[a].push_back(s);qw[s]+=cap[a];
        }
    }
    for(int z=0;z<sz;z++){
        State &x=st[z];int d=0;
        for(int a=0;a<8;a++){x.c[a]=z/stepv[a]%(cap[a]+1);d+=x.c[a];}
        x.depth=d;
        for(int a=0;a<8;a++)x.blue[a]=wt(x,BM[a]);
    }
    for(int z=0;z<sz;z++){
        State &x=st[z];int d=x.depth;
        for(auto ab:rectangles)
            if(wt(x,ab.first)>m&&wt(st[full-z],ab.second)>m){x.ok=false;break;}
        for(int a=0;a<8;a++)if(x.c[a]<cap[a])
            x.cost[a]=max(0,dc(d)-int(x.blue[a]))+
                      max(0,dr(d)-int(st[full-z-stepv[a]].blue[a]));
    }
    st[0].f=st[full].g=0;
    for(int z=0;z<sz;z++)if(st[z].ok)
        for(int a=0;a<8;a++)if(st[z].c[a]<cap[a]){
            State &y=st[z+stepv[a]];
            if(y.ok)y.f=min(y.f,st[z].f+st[z].cost[a]);
        }
    for(int z=full-1;z>=0;z--)if(st[z].ok)
        for(int a=0;a<8;a++)if(st[z].c[a]<cap[a]&&st[z+stepv[a]].ok)
            st[z].g=min(st[z].g,st[z+stepv[a]].g+st[z].cost[a]);
    slack=5*m*m+5*m+2-n*(n-1)/2;
    for(int e=1;e<=2*m;e++)slack+=n-e;
    E rr{},cc{};
    deadline=Clock::now()+chrono::seconds(atoi(argv[2]));
    dfs(0,0,0,0,rr,cc,0,true);
    printf("m=%d timeout=%d hit=%d calls=%llu\n",m,timeout,hit,(unsigned long long)calls);
    printf("nodes by depth:");for(int d=0;d<=n;d++)printf(" %llu",(unsigned long long)nodes[d]);
    printf("\npruned cut, local, path, endpoint, clique:");
    for(auto h:pruned)printf(" %llu",(unsigned long long)h);
    puts("");fflush(stdout);
}
'''
p=Path(tempfile.mkdtemp(prefix="marked-cut-dfs-"))
(p/"s.cpp").write_text(src)
exe=p/"s"
cc=next(shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x))
subprocess.run([cc,"-O3","-std=c++17",str(p/"s.cpp"),"-o",str(exe)],check=True)
print("directory:",p,flush=True)
for m in (6,7):
    subprocess.run([str(exe),str(m),"125"],check=True)
```
