```python
import shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using B=unsigned char;
using V=array<B,30>;
const int W[]={5,6,6,4,2,1,2,4};
int st[8],full,blue[8],common_[256],word_[30],sm[31],ec[30],oc[30];
vector<array<B,256>> wt;
vector<B> pref;
long long nodes[31],tries,leaves;
double deadline;
bool stopped;
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
void verify(){
    int H[30][30]={},D[30][30]={},mx=1,tri=0;
    for(int g=1;g<30;g++)for(int i=0;i+g<30;i++){
        int j=i+g;if(!(blue[word_[i]]>>word_[j]&1))continue;
        H[i][j]=D[i][j]=2;
        for(int k=i+1;k<j;k++){
            H[i][j]=max(H[i][j],1+D[k][j]);
            D[i][j]=max(D[i][j],1+H[i][k]);
        }
        mx=max(mx,H[i][j]);
    }
    for(int i=0;i<30;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
        tri+=!((blue[word_[i]]>>word_[j]&1)||(blue[word_[j]]>>word_[k]&1)||
               (blue[word_[i]]>>word_[k]&1));
    printf("FULL ");for(int a:word_)printf("%d",a);
    printf(" longest blue forward AP=%d red triangles=%d\n",mx,tri);fflush(stdout);
    if(mx<=12&&tri==0)exit(0);
    abort();
}
// Read the word right-to-left. Undo the rank-counter update row by row.
// o[j] is the exact current column counter (at the bottom of the
// unprocessed prefix). At a blue cell, its two OUTPUTS x,y must obey:
//   y=x+1: undo column increase, to x-d;
//   y=x>0: undo row increase, to y-1-d.
// d>=0 is the extra jump beyond 1. Terminal shortages and d sum to 3.
void dfs(int i,int m,const V &o,int budget,int root);
struct Strip {
    int i,m,root,a,lb[30],ub[30],suffixblue[31];
    V v;
    void scan(int j,int x,int budget){
        if(stopped)return;
        if(x>suffixblue[j]+budget || x>30-j)return;
        if(j==30){
            if(x)return;
            for(int y=oc[i];y>=max(0,oc[i]-budget);y--){
                if(y<lb[i]||y>i)continue;
                v[i]=y;
                dfs(i-1,m,v,budget-(oc[i]-y),root);
                if(stopped)return;
            }
            return;
        }
        int y=v[j];
        if(!(blue[a]>>word_[j]&1)){
            if(y>=lb[j] && y<=ub[j])scan(j+1,x,budget);
        }else if(y==x+1){
            int high=min(x,ub[j]),low=max(x-budget,lb[j]);
            for(int old=high;old>=low;old--){
                v[j]=old;
                scan(j+1,x,budget-(x-old));
            }
            v[j]=y;
        }else if(y==x && x>0 && y>=lb[j] && y<=ub[j]){
            for(int old=x-1;old>=max(0,x-1-budget);old--)
                scan(j+1,old,budget-(x-1-old));
        }
    }
};
void dfs(int i,int m,const V &o,int budget,int root){
    if(stopped)return;
    nodes[29-i]++;
    if((++tries&65535)==0 && now()>deadline){stopped=true;return;}
    if(i<0){leaves++;verify();return;}
    // For j>i, the future column counter o[j] has to be spent by
    // preceding blue edges or extra column jumps. These jumps are
    // distinct from deficiencies assigned to vertices in the prefix.
    int shortcols=0;
    for(int j=i+1;j<30;j++)shortcols+=max(0,o[j]-wt[m][blue[word_[j]]]);
    if(shortcols+pref[m]>budget)return;
    for(int a=0;a<8;a++)if((i!=29||a==root)&&wt[m][1<<a]){
        int u=m-st[a];
        if(pref[u]>budget)continue;
        word_[i]=a;sm[i]=full-u;
        Strip S;S.i=i;S.m=u;S.root=root;S.a=a;S.v=o;
        S.suffixblue[30]=0;
        for(int j=29;j>i;j--)S.suffixblue[j]=S.suffixblue[j+1]+(blue[a]>>word_[j]&1);
        bool ok=true;
        for(int j=i;j<30;j++){
            // Lower bound at column j after only prefix [0,i) rows:
            // a complete blue biclique supplies an odd alternating
            // prefix of 2h-1 edges ending in column j, for either order
            // of its h left vertices. This includes the h=1 case.
            int mask=blue[word_[j]],best=0;
            for(int t=mask;t;t=(t-1)&mask)
                best=max(best,(int)min(wt[u][t],wt[sm[j]][common_[t]]));
            S.lb[j]=best;S.ub[j]=min(i,oc[j]);
            if(j>i && (o[j]<best || (o[j]>i+1))){ok=false;break;}
        }
        if(!ok)continue;
        for(int x=ec[i];x>=max(0,ec[i]-budget);x--)
            S.scan(i+1,x,budget-(ec[i]-x));
        if(stopped)return;
    }
}
int main(){
    int n=1;
    for(int a=0;a<8;a++){
        st[a]=n;n*=W[a]+1;
        for(int b=0;b<8;b++){int d=(a-b+8)%8;if(d!=1&&d!=4&&d!=7)blue[a]|=1<<b;}
    }
    for(int t=0;t<256;t++){
        int x=255;for(int a=0;a<8;a++)if(t>>a&1)x&=blue[a];common_[t]=x;
    }
    for(int i=0;i<30;i++){
        ec[i]=min({5,i,29-i});
        oc[i]=min({6,i,30-i});
    }
    full=n-1;wt.resize(n);pref.resize(n);
    for(int m=0;m<n;m++){
        int cnt[8];
        for(int a=0;a<8;a++)cnt[a]=m/st[a]%(W[a]+1);
        for(int t=1;t<256;t++)wt[m][t]=wt[m][t&(t-1)]+cnt[__builtin_ctz(t)];
    }
    // A vertex with fewer available blue incident edges than its
    // corresponding counter capacity requires that much shortage
    // or extra jump. Minimize this bound over all prefix orders.
    for(int m=1;m<n;m++){
        int i=wt[m][255]-1,best=100;
        for(int a=0;a<8;a++)if(wt[m][1<<a]){
            int u=m-st[a];
            int b=max(0,oc[i]-wt[u][blue[a]])+max(0,ec[i]-wt[full-m][blue[a]]);
            best=min(best,b+pref[u]);
        }
        pref[m]=best;
    }
    for(int root=0;root<8;root++){
        fill(nodes,nodes+31,0);leaves=tries=0;stopped=false;deadline=now()+29;
        V o{};dfs(29,full,o,3,root);
        printf("LAST %d %s; full %lld nodes %lld; depths:",root,stopped?"PARTIAL":"EXHAUSTED",leaves,tries);
        for(auto z:nodes)printf(" %lld",z);puts("");fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/'inverse.cpp').write_text(src)
    cc = shutil.which('c++') or shutil.which('g++') or shutil.which('clang++')
    subprocess.run([cc,'-O3','-std=c++17',str(p/'inverse.cpp'),'-o',str(p/'inverse')],check=True)
    subprocess.run([str(p/'inverse')],check=True,timeout=255)
```
