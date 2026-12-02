```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using B=unsigned char;
using Profile=array<B,9>;
using Table=array<Profile,8>;
const int W[]={5,6,6,4,2,1,2,4};
int step_[8],full,bl[9][8],L[16],R[16],lp[16],rp[16];
vector<Table> near_,far_;
vector<Profile> guar;
vector<array<B,8>> cnt;
int odd_[16][16],even_[16][16],inc[8],apnbr[13][2],nd[13];
long long nodes[31],rejects[6],leaves;
double deadline;
bool stopped;
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int cost(int pre,int a,int pos){
    int in=0,out=0;
    for(int t=0;t<8;t++) if(bl[a][t]){
        in+=cnt[pre][t]; out+=W[t]-cnt[pre][t]-(t==a);
    }
    return max(0,min({6,pos,30-pos})-in)+max(0,min({5,pos,29-pos})-out);
}
// Necessary gap test, allowing every still-unplaced clique type at an unknown rank.
bool gaps(int nl,int nr){
    for(int h=0;h<8;h++){
        int mask=(1<<h)|(1<<((h+3)%8))|(1<<((h+6)%8));
        if(W[h]+W[(h+3)%8]+W[(h+6)%8]!=12) continue;
        int ranks[12]={},p=0,q=12,mid=0;
        for(int i=0;i<nl;i++) if(mask>>L[i]&1) ranks[p++]=1<<L[i];
        for(int j=0;j<nr;j++) if(mask>>R[j]&1) ranks[--q]=1<<R[j];
        int rem=full-lp[nl]-rp[nr];
        for(int a=0;a<8;a++) if((mask>>a&1)&&cnt[rem][a]) mid|=1<<a;
        for(int z=p;z<q;z++) ranks[z]=mid;
        for(int side=0;side<2;side++){
            int g=side?12:0;
            for(int i=0;i<(side?nr:nl);i++){
                int a=side?R[i]:L[i];
                if(mask>>a&1){g+=side?-1:1;continue;}
                bool hit=false;
                for(int u=0;u<nd[g];u++){
                    int z=apnbr[g][u];
                    hit|=(ranks[z-(z>g)]&inc[a])!=0;
                }
                if(!hit)return false;
            }
        }
    }
    return true;
}
void verify(int nl,int nr){
    vector<int> v(L,L+nl);
    for(int j=nr-1;j>=0;j--)v.push_back(R[j]);
    int H[30][30]={},D[30][30]={},mx=1,tri=0;
    for(int d=1;d<30;d++)for(int i=0;i+d<30;i++){
        int j=i+d;
        if(!bl[v[i]][v[j]])continue;
        H[i][j]=D[i][j]=2;
        for(int k=i+1;k<j;k++){
            H[i][j]=max(H[i][j],1+D[k][j]);
            D[i][j]=max(D[i][j],1+H[i][k]);
        }
        mx=max(mx,H[i][j]);
    }
    if(mx<=12){
        for(int i=0;i<30;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
            tri+=!(bl[v[i]][v[j]]||bl[v[j]][v[k]]||bl[v[i]][v[k]]);
        printf("CANDIDATE ");for(int a:v)printf("%d",a);
        printf(" maximum forward AP=%d red triangles=%d\n",mx,tri);fflush(stdout);exit(0);
    }
}
void dfs(int nl,int nr,int slack,int root){
    int d=nl+nr,rem=full-lp[nl]-rp[nr];
    if((++nodes[d]&4095)==0 && now()>deadline){stopped=true;return;}
    if(d==30){leaves++;verify(nl,nr);return;}
    bool left=nl==nr;
    for(int a=0;a<8;a++){
        if((!d&&a!=root)||!cnt[rem][a])continue;
        int i0=nl,j0=nr,nl1=nl+left,nr1=nr+!left;
        int before=left?lp[nl]:full-rp[nr]-step_[a];
        int s=slack+cost(before,a,left?nl:29-nr);
        if(s>3){rejects[0]++;continue;}
        if(left){L[nl]=a;lp[nl+1]=lp[nl]+step_[a];j0=0;}
        else{R[nr]=a;rp[nr+1]=rp[nr]+step_[a];i0=0;}
        bool ok=true;
        for(int i=i0;i<nl1&&ok;i++) for(int j=j0;j<nr1&&ok;j++){
            int x=L[i],y=R[j],o=0,e=0;
            if(bl[x][y]){
                o=1;
                for(int b=0;b<j;b++) if(even_[i][b])o=max(o,1+even_[i][b]);
                for(int b=0;b<i;b++) if(odd_[b][j])e=max(e,1+odd_[b][j]);
                int m=full-lp[i+1]-rp[j+1];
                int tailO=guar[m][y],tailE=guar[m][x];
                if(i+1<nl1){
                    tailO=max(tailO,(int)near_[m][L[i+1]][y]);
                    tailE=max(tailE,(int)far_[m][L[i+1]][x]);
                }
                if(j+1<nr1){
                    tailO=max(tailO,(int)far_[m][R[j+1]][y]);
                    tailE=max(tailE,(int)near_[m][R[j+1]][x]);
                }
                if(o+1+tailO>=13 || (e && e+1+tailE>=13))ok=false;
            }
            odd_[i][j]=o;even_[i][j]=e;
        }
        if(!ok){rejects[1]++;continue;}
        if(!gaps(nl1,nr1)){rejects[2]++;continue;}
        dfs(nl1,nr1,s,root);
        if(stopped)return;
    }
}
int main(){
    int n=1;
    for(int a=0;a<8;a++){step_[a]=n;n*=W[a]+1;}
    full=n-1;near_.resize(n);far_.resize(n);guar.resize(n);cnt.resize(n);
    for(int a=0;a<9;a++)for(int b=0;b<8;b++){
        int d=(a-b+8)%8;
        bl[a][b]=a==8||(d!=1&&d!=4&&d!=7);
        if(a<8&&!bl[a][b])inc[a]|=1<<b;
    }
    int path[]={0,12,1,11,2,10,3,9,4,8,5,7,6};
    for(int i=0;i<12;i++){
        apnbr[path[i]][nd[path[i]]++]=path[i+1];
        apnbr[path[i+1]][nd[path[i+1]]++]=path[i];
    }
    // Guaranteed continuation length from a previous type t (8 = free start).
    // near/far condition on a known letter at the desired/opposite end.
    // For ends a,b: discard b; discard a; or take a and switch desired end.
    for(int m=1;m<n;m++){
        int len=0;
        for(int a=0;a<8;a++){cnt[m][a]=(m/step_[a])%(W[a]+1);len+=cnt[m][a];}
        memset(&near_[m],63,sizeof(Table));memset(&far_[m],63,sizeof(Table));
        guar[m].fill(63);
        for(int a=0;a<8;a++)if(cnt[m][a]){
            if(len==1){
                for(int t=0;t<9;t++)guar[m][t]=near_[m][a][t]=far_[m][a][t]=bl[t][a];
                continue;
            }
            for(int b=0;b<8;b++)if(cnt[m][b]>(a==b)){
                int ma=m-step_[a],mb=m-step_[b];
                for(int t=0;t<9;t++){
                    int v=max((int)near_[mb][a][t],(int)far_[ma][b][t]);
                    if(bl[t][a])v=max(v,1+near_[ma][b][a]);
                    near_[m][a][t]=min((int)near_[m][a][t],v);
                    far_[m][b][t]=min((int)far_[m][b][t],v);
                }
            }
            for(int t=0;t<9;t++)guar[m][t]=min(guar[m][t],near_[m][a][t]);
        }
    }
    printf("full multiset guaranteed continuation, previous 0..7 then free:");
    for(int t=0;t<9;t++)printf(" %d",guar[full][t]);puts("");
    for(int a=0;a<8;a++)printf("first type %d: guarantee %d\n",a,near_[full][a][8]);
    fflush(stdout);
    if(guar[full][8]>=13)return 0;
    for(int root=0;root<8;root++){
        memset(nodes,0,sizeof(nodes));memset(rejects,0,sizeof(rejects));leaves=0;
        stopped=false;deadline=now()+25;
        if(near_[full][root][8]<13)dfs(0,0,0,root);
        printf("first %d %s; rejects slack/core/gap %lld %lld %lld; leaves %lld; accepted depth counts:",
               root,stopped?"PARTIAL":"EXHAUSTED",rejects[0],rejects[1],rejects[2],leaves);
        for(long long z:nodes)printf(" %lld",z);puts("");fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/'order.cpp').write_text(src)
    cc = shutil.which('c++') or shutil.which('g++') or shutil.which('clang++')
    if cc is None:
        print("No C++ compiler available")
    else:
        subprocess.run([cc,'-O3','-std=c++17',str(p/'order.cpp'),'-o',str(p/'order')],check=True)
        subprocess.run([str(p/'order')],check=True,timeout=255)
```
