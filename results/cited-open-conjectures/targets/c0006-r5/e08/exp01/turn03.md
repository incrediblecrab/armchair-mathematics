```python
import base64, json, shutil, subprocess, tempfile, zlib
from pathlib import Path

payload = r"""c-nQBYnH+=2!%J)AC^Z(*Wz*i+nCyfzy%zSw&ybiBsajk-*1uQJn1-Jd_2$N<mdIiu5u`Sj`#bzJ@kIj^&S^G?>jx@x{gBwnQJED>yEEAyr1H0HQz5I64rd5qU(79J9OVkA+|<tVm7|lu?arq@%S3O-?&EZ--SeHT#2}M`(19?f9ZTmLWGlOAYVIt*z5c32xMj{lKE^T)1MPrL>G~j5nCg{vIerE`h31y|GMISK92M6D~;FRA?M$5s$P0gejVpS9|vDwKb{BC)3oy4)%iK*=e^U;zdP6QabJINQ<d?V<GOz8r{mh%H(u>eKJLA7&bQ{Pote9iOY7Ho_G>)*ovhlKTJ1QuevN0p#<O2t?`&tDh~GThH=gZ}?LXR~@SOtpc#ylDo-6ouew~uQIrtUe?iacH?YSoV?w10eXJwt4!k5+yUs^1D<-6s$UbkOu_^fr6^W2BRmtHp4bsqD+>pCwTmqsVLHIDnG`^;fJb=82JH{&^Px@!jJ$8wP4u^d!R;jCJmw5oC5-<jQ-{~2|teZX}`jC|~!c0TJ^u2;0{r?x!TE98EzY1hNf4ww3ayxPfmrd{7UJ5uTla<n5WZ<v2sH9qHAA#Vzt8~eI)lkGcK*k9-9cYt5BKRs6c%*<E)Om$cLlUMyrUiD-1LG{aR-gxT)_Y1l2*X(rC*q1hMkw?E`ahrmG>sAKx;T@>uwBtn1dtZ>tKJUoA4kI5BzlQh~xW|v&<L@~^oEqZimJ7t$=}Pu2HY*($zA8cCs}ca$UD>(i4Docjbxw_a&ri>@U(b*GrB?sCb%i=XZaSeduWI4~^9+@FwdY#wEA$;I^QtD!tzVy4d!GIJyo!E(F4e@jweNGOv^?AQ`7_$#GA~6Q`#z=lN*f;M94hk+1Lr1An@@5)#&bM4Z<rlg|KFhwDa{oMyw+#q`5aN2Ln80$E!|Of@nD});QGT(7Z3Ke$W61^FaL<sw3F96SBTSjv}32my37Ec`;PJ4cZ`oxACSx5cjVSbXrBs;M}g-)LZuHP&;5c*zvGq*#G`jS9O{4M66!F8ei!>l=A7*3K0={C#y*mHwv+n>mA>hAsMVY7v;Lb$T}2*srCV31AKio+Ui%Aj*N^VZV?M|Bi}oYepp&uVLBGh|Z{!;E6S>F3r5{P+0{>rg=|>FQ`-`pTHve4Ci+rxXe<dP0G5"""
data = json.loads(zlib.decompress(base64.b85decode(payload)))
rows = [(g,w) for g,ws in data for w in ws]
inp = ''.join(f"{i} {len(g)}\n{' '.join(map(str,g))}\n{' '.join(map(str,w))}\n"
              for i,(g,w) in enumerate(rows))

src = r"""
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int id,n,g[12],w[12],remn[12],L[16],R[16],ind[128],ni;
int pref[16][128],suff[16][128],lp[16][16],rp[16][16];
int extL[12],extR[12],totalCB[12],placedL[12],placedR[12];
long long nodes,exteriors,exactleaves,prCore,prOuter,prClique,tot[8];
int maxdepth;
bool interrupted;
Clock::time_point deadline;

bool cliqueTail(int x,int i,int j,int len){
    if(len<2)return false;
    for(int k=0;k<ni;k++)
        if((ind[k]>>x&1) && len+pref[i][k]-suff[j][k]>=13)return true;
    return false;
}
bool cell(int i,int j){
    int x=L[i],y=R[j];
    int p=lp[i][j-1],q=rp[i-1][j];
    lp[i][j]=p;rp[i][j]=q;
    if(g[x]>>y&1)return true;
    if(q){
        lp[i][j]=max(p,q+1);
        if(cliqueTail(x,i,j,q+1))return false;
    }
    rp[i][j]=max(q,p+1);
    return !cliqueTail(y,i,j,p+1);
}
// Treat the unknown interval as a repeated dummy vertex representing an
// independent set of remaining types. Use only universally blue contacts.
bool forced(int a,int b,int mask){
    int v[30],z=0,dummy=n,m=0,active=0;
    for(int i=1;i<=a;i++)v[z++]=L[i];
    for(int x=0;x<n;x++)if(remn[x]&&(mask>>x&1)){
        m+=remn[x];active|=1<<x;
    }
    for(int j=0;j<m;j++)v[z++]=dummy;
    for(int j=b;j>=1;j--)v[z++]=R[j];
    if(z<13)return false;
    int bad[12];
    bad[n]=0;
    for(int x=0;x<n;x++){
        bad[x]=g[x];
        if(g[x]&active){bad[x]|=1<<n;bad[n]|=1<<x;}
    }
    int col[30]={};
    for(int i=z-2;i>=0;i--){
        int row=0,red=bad[v[i]];
        for(int j=i+1;j<z;j++)if(!(red>>v[j]&1)){
            int l=max(2,1+col[j]),r=max(2,1+row);
            if(l>=13)return true;
            row=max(row,l);col[j]=max(col[j],r);
        }
    }
    return false;
}
void witness(int a,int b){
    vector<int> v(L+1,L+a+1);
    for(int j=b;j;j--)v.push_back(R[j]);
    int red=0,tri=0;
    long long la[30][30]{},ra[30][30]{};
    for(int i=0;i<30;i++)for(int j=i+1;j<30;j++){
        if(g[v[i]]>>v[j]&1){
            red++;
            for(int k=0;k<i;k++)tri+=bool(g[v[k]]>>v[i]&1)&&bool(g[v[k]]>>v[j]&1);
        }else la[i][j]=ra[i][j]=1;
    }
    for(int s=3;s<=13;s++)for(int d=29;d;d--)for(int i=0;i+d<30;i++){
        int j=i+d;if(g[v[i]]>>v[j]&1)continue;
        long long u=0,t=0;
        for(int k=i+1;k<j;k++){u+=ra[k][j];t+=la[i][k];}
        la[i][j]=u;ra[i][j]=t;
    }
    long long count=0;for(auto &row:la)for(auto x:row)count+=x;
    assert(!count&&!tri&&red==171);
    cout<<"WITNESS graph "<<id<<" word ";
    for(int x:v)cout<<"0123456789A"[x];
    cout<<" red "<<red<<" triangles "<<tri<<" AP13 "<<count<<endl;exit(0);
}
void dfs(int a,int b,int lmask,int rmask){
    if(interrupted)return;
    nodes++;int d=a+b;maxdepth=max(maxdepth,d);
    if(!(nodes%1024)&&Clock::now()>deadline){interrupted=true;return;}
    if(d==30){
        exactleaves++;
        if(!forced(a,b,0))witness(a,b);
        return;
    }
    if(d>=9){
        for(int k=0;k<ni;k++)if(forced(a,b,ind[k])){prClique++;return;}
    }
    if(d==11){
        exteriors++;
        for(int x=0;x<n;x++){
            extL[x]=extR[x]=totalCB[x]=0;
            for(int i=1;i<=a;i++)extL[x]+=(g[x]>>L[i])&1;
            for(int j=1;j<=b;j++)extR[x]+=(g[x]>>R[j])&1;
            for(int y=0;y<n;y++)if(!(g[x]>>y&1))totalCB[x]+=remn[y];
        }
    }
    bool left=(d%2==0);
    for(int x=0;x<n&&!interrupted;x++)if(remn[x]){
        if(left&&a<7&&(lmask&g[x]))continue;
        if(!left&&b<6&&(rmask&g[x]))continue;
        if(d>=11){
            int near=(left?placedL:placedR)[x];
            int far=totalCB[x]-1-near;
            if(near<(left?extL:extR)[x]||far<(left?extR:extL)[x]){
                prCore++;continue;
            }
        }
        int i=a+left,j=b+!left;
        bool ok=true;
        if(left){
            L[i]=x;lp[i][0]=1;
            for(int k=0;k<ni;k++)pref[i][k]=pref[a][k]-(ind[k]>>x&1);
            for(int u=1;u<=b&&ok;u++)ok=cell(i,u);
        }else{
            R[j]=x;rp[0][j]=0;
            for(int k=0;k<ni;k++)suff[j][k]=suff[b][k]+(ind[k]>>x&1);
            for(int u=1;u<=a&&ok;u++)ok=cell(u,j);
        }
        if(!ok){prOuter++;continue;}
        remn[x]--;
        int *used=left?placedL:placedR;
        if(d>=11)for(int y=0;y<n;y++)used[y]+=!(g[x]>>y&1);
        dfs(i,j,lmask|(left?(1<<x):0),rmask|(!left?(1<<x):0));
        if(d>=11)for(int y=0;y<n;y++)used[y]-=!(g[x]>>y&1);
        remn[x]++;
    }
}
int main(){
    int done[2]{},attempt[2]{};
    while(cin>>id>>n){
        for(int i=0;i<n;i++)cin>>g[i];
        for(int i=0;i<n;i++){cin>>w[i];remn[i]=w[i];}
        // Pilot: unrestricted exterior orders, not just sorted ones.
        if(id!=0&&id!=1&&id!=27&&id!=28&&id!=73&&id!=147&&id!=227)continue;
        ni=0;
        for(int m=1;m<(1<<n);m++){
            bool ok=true;int forbidden=m,weight=0;
            for(int x=0;x<n;x++)if(m>>x&1){
                ok&=!(g[x]&m);forbidden|=g[x];weight+=w[x];
            }
            if(ok&&forbidden==(1<<n)-1){
                assert(ni<128);ind[ni]=m;pref[0][ni++]=weight;
            }
        }
        interrupted=false;nodes=exteriors=exactleaves=prCore=prOuter=prClique=0;maxdepth=0;
        deadline=Clock::now()+chrono::seconds(31);
        dfs(0,0,0,0);
        cout<<id<<" weights ";
        for(int i=0;i<n;i++)cout<<w[i]<<",";
        cout<<(interrupted?" PARTIAL":" EXHAUSTED")<<" nodes "<<nodes<<" depth "<<maxdepth
            <<" exterior-orders-through-filter "<<exteriors<<" leaves "<<exactleaves
            <<" neighbour-reject "<<prCore<<" outer-AP-clique-reject "<<prOuter
            <<" induced-clique-word-reject "<<prClique<<endl;
    }
}
"""
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"pilot.cpp"; e=Path(d)/"pilot"
    p.write_text(src)
    subprocess.run([cc,"-O3","-std=c++17",str(p),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=inp,text=True,check=True,timeout=260)
```
