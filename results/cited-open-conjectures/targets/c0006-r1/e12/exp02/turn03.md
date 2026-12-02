```python
import shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
using namespace std;
using A=array<int,16>;
const int W[]={5,6,6,4,2,1,2,4}, INF=4;
int L[16],R[16],remn[8],B[8][8];
long long nodes[31],reject[3],leaves;
double deadline;
bool stopped;
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}

// A row counter e records maximum reachable even length 2e, and a
// column counter o records maximum odd length 2o-1 (0 means absent).
// Process rows from the left, columns from the right. At a blue cell
// the odd length is 2e+1, the even length is 2o if o>0.
// Exactly one counter increases. The amount beyond +1 is wasted capacity.
int cell(int &e,int &o){
    if(e>=o){int waste=e-o;o=e+1;return waste;}
    if(o==6)return INF; // a forward AP with 12 edges
    int waste=o-e-1;e=o;return waste;
}

// For one column outside the right suffix, scan its preceding known
// left rows. Allow each row independently any incoming counter between
// its exact suffix-boundary value and its geometric maximum.
int col(int a,int num,int jlo,int jhi,bool terminal,const A& E){
    int f[7]={0,4,4,4,4,4,4};
    int cap=terminal?min({6,jlo,30-jlo}):6;
    for(int i=0;i<num;i++)if(B[L[i]][a]){
        int g[7]={4,4,4,4,4,4,4},top=min({5,i,29-jlo});
        for(int o=0;o<=cap;o++)if(f[o]<4){
            for(int e=E[i];e<=top;e++){
                int x=e,y=o,v=cell(x,y);
                if(y<=cap)g[y]=min(g[y],f[o]+v);
            }
        }
        copy(g,g+7,f);
    }
    int ans=4;
    for(int o=0;o<=cap;o++)ans=min(ans,f[o]+(terminal?cap-o:0));
    return ans;
}

// Dual strip: one row outside the left prefix against known right
// columns, with independently relaxed incoming column counters.
int row(int a,int num,int ihi,bool terminal,const A& O){
    int f[6]={0,4,4,4,4,4};
    int cap=terminal?min({5,ihi,29-ihi}):5;
    for(int j=0;j<num;j++)if(B[a][R[j]]){
        int g[6]={4,4,4,4,4,4},top=min({6,j+1,ihi});
        for(int e=0;e<=cap;e++)if(f[e]<4){
            for(int o=O[j];o<=top;o++){
                int x=e,y=o,v=cell(x,y);
                if(x<=cap)g[x]=min(g[x],f[e]+v);
            }
        }
        copy(g,g+6,f);
    }
    int ans=4;
    for(int e=0;e<=cap;e++)ans=min(ans,f[e]+(terminal?cap-e:0));
    return ans;
}
int bound(int p,int q,const A& E,const A& O,int waste){
    // Disjoint cells: LxR already charged, then LxM, MxR, LxL, RxR.
    // Terminal shortages are charged only for L columns and R rows.
    for(int a=0;a<8;a++)if(remn[a]){
        waste+=remn[a]*col(a,p,p,29-q,false,E);
        if(waste>3)return waste;
        waste+=remn[a]*row(a,q,29-q,false,O);
        if(waste>3)return waste;
    }
    for(int j=0;j<p;j++){
        waste+=col(L[j],j,j,j,true,E);
        if(waste>3)return waste;
    }
    for(int i=0;i<q;i++){
        waste+=row(R[i],i,29-i,true,O);
        if(waste>3)return waste;
    }
    return waste;
}
void verify(int p,int q){
    int v[30],H[30][30]={},D[30][30]={},mx=1,tri=0;
    for(int i=0;i<p;i++)v[i]=L[i];
    for(int j=0;j<q;j++)v[29-j]=R[j];
    for(int d=1;d<30;d++)for(int i=0;i+d<30;i++){
        int j=i+d;
        if(!B[v[i]][v[j]])continue;
        H[i][j]=D[i][j]=2;
        for(int k=i+1;k<j;k++){
            H[i][j]=max(H[i][j],1+D[k][j]);
            D[i][j]=max(D[i][j],1+H[i][k]);
        }
        mx=max(mx,H[i][j]);
    }
    if(mx<=12){
        for(int i=0;i<30;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
            tri+=!(B[v[i]][v[j]]||B[v[i]][v[k]]||B[v[j]][v[k]]);
        printf("CANDIDATE ");for(int a:v)printf("%d",a);
        printf(" max forward blue AP %d red triangles %d\n",mx,tri);fflush(stdout);exit(0);
    }
}
void dfs(int p,int q,const A& E,const A& O,int waste,int root){
    int d=p+q;
    if((++nodes[d]&1023)==0 && now()>deadline){stopped=true;return;}
    if(d==30){leaves++;verify(p,q);return;}
    bool left=p==q;
    for(int a=0;a<8;a++)if(remn[a]&&(d||a==root)){
        A e=E,o=O;
        int s=waste,pp=p+left,qq=q+!left;
        if(left){
            L[p]=a;
            for(int j=0;j<q&&s<=3;j++)if(B[a][R[j]])s+=cell(e[p],o[j]);
        }else{
            R[q]=a;
            for(int i=0;i<p&&s<=3;i++)if(B[L[i]][a])s+=cell(e[i],o[q]);
        }
        if(s>3){reject[0]++;continue;}
        remn[a]--;
        if(bound(pp,qq,e,o,s)<=3)dfs(pp,qq,e,o,s,root);
        else reject[1]++;
        remn[a]++;
        if(stopped)return;
    }
}
int main(){
    for(int a=0;a<8;a++)for(int b=0;b<8;b++){
        int z=(a-b+8)%8;B[a][b]=z!=1&&z!=4&&z!=7;
    }
    int caps=0,blue=0;
    for(int i=0;i<30;i++)caps+=min({5,i,29-i})+min({6,i,30-i});
    for(int a=0;a<8;a++){
        blue+=W[a]*(W[a]-1)/2;
        for(int b=0;b<a;b++)blue+=B[a][b]*W[a]*W[b];
    }
    printf("capacity %d blue edges %d jump-plus-shortage budget %d\n",caps,blue,caps-blue);
    if(caps-blue!=3)return 1;
    A zero{};
    for(int a=0;a<8;a++){
        copy(W,W+8,remn);fill(nodes,nodes+31,0);fill(reject,reject+3,0);
        leaves=0;stopped=false;deadline=now()+29;
        dfs(0,0,zero,zero,0,a);
        printf("first %d %s rectangle/strip rejects %lld %lld leaves %lld nodes:",
               a,stopped?"PARTIAL":"EXHAUSTED",reject[0],reject[1],leaves);
        for(auto x:nodes)printf(" %lld",x);puts("");fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/'strip.cpp').write_text(src)
    cc = shutil.which('c++') or shutil.which('g++') or shutil.which('clang++')
    subprocess.run([cc,'-O3','-std=c++17',str(p/'strip.cpp'),'-o',str(p/'strip')],check=True)
    subprocess.run([str(p/'strip')],check=True,timeout=255)
```
