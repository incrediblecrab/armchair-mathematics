```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path

# Necessary projection-only cuts for every remaining case (>=3 mixed sites,
# not all differences on one line). Two mixed sites are incompatible if
# their tag differences are not contained in a single common binary line.
# A projected witness partial at two incompatible sites has all four XORs:
# either the two two-element XOR sets have different directions, or one
# set has >=3 elements and the other >=2. Switching one selected term
# with one unselected term realizes every local tag difference as a
# difference of attainable XORs, at EVERY proper nonempty pick length.
#
# Among >=3 mixed sites with an incompatible pair there exists a wedge:
# a mixed center I incompatible with two mixed leaves J,K. Indeed any
# third mixed site must be incompatible with at least one of the pair.
# Enumerate capacity boxes surviving the two compulsory absent edges.
# Also use the implications from additional necessarily mixed sites.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint64_t;
using V=array<int,10>;
const int X[]={0,1,0,1,2,0,0,1,0,1}, Y[]={0,0,1,1,0,2,0,0,1,1};
const int pw[]={1,10,100,1000,10000,100000};
const int refl[]={0,2,1,3,5,4,6,8,7,9};
const U ones=0x0101010101010101ULL;
U shiftxy(U z,int x,int y){
    x&=7;y&=7;
    if(x){
        U lo=ones*((1u<<x)-1);
        z=((z<<x)&~lo)|((z>>(8-x))&lo);
    }
    if(y)z=(z<<(8*y))|(z>>(64-8*y));
    return z;
}
int point(int u,int x,int y){
    return ((((u>>3)+y)&7)<<3)|(((u&7)+x)&7);
}
struct Plane {
    int st,n,sgn;
    vector<array<U,25>> t;
    Plane(int S,int N,int g):st(S),n(N),sgn(g){
        int lim=pw[n-1]*10;
        t.resize(lim);t[0][0]=1;
        for(int p=1;p<lim;p++){
            int j=0,q=p;while(q%10==0){q/=10;j++;}
            const auto &a=t[p-pw[j]];
            auto &b=t[p];b[0]=1;
            for(int h=1;h<=24;h++)
                b[h]=a[h]|shiftxy(a[h-1],sgn*X[st+j],sgn*Y[st+j]);
        }
    }
    int code(const V&c)const{
        int u=0;for(int j=0;j<n;j++)u+=pw[j]*c[st+j];return u;
    }
    void recover(int p,int h,int u,V&w)const{
        for(int j=0;j<n;j++){
            int c=p/pw[j]%10,idx=st+j;
            p-=pw[j]*c;
            int k=0;
            while(k<=c && k<=h && !(t[p][h-k]&(U(1)<<u))){
                u=point(u,-sgn*X[idx],-sgn*Y[idx]);k++;
            }
            if(k>c||k>h){puts("ERROR recovery");exit(2);}
            w[idx]+=k;h-=k;
        }
        if(u||h){puts("ERROR state");exit(2);}
    }
};
Plane *bot,*top;
bool partial(int i,int j,const V&c,V&w){
    if(c[i]<2||c[j]<2)return false;
    V d=c;d[i]-=2;d[j]-=2;  // reserve one used and one unused per site
    int p=bot->code(d),q=top->code(d),ht=(i>=6)+(j>=6),hb=2-ht;
    int x=X[i]+X[j],y=Y[i]+Y[j];
    for(int L:{8,24})for(int h=0;h<=L;h+=8){
        int b=L-h-hb,t=h-ht;
        if(b<0||t<0)continue;
        U z=bot->t[p][b]&shiftxy(top->t[q][t],-x,-y);
        if(z){
            int u=__builtin_ctzll(z);
            w={};w[i]=w[j]=2;  // output thresholds, INCLUDING unused reserve
            bot->recover(p,b,u,w);
            top->recover(q,t,point(u,x,y),w);
            int sx=0,sy=0,sz=0,ss=0;
            for(int a=0;a<10;a++){
                int v=w[a]-(a==i||a==j);
                if(w[a]>c[a]||v<0){puts("ERROR bound");exit(2);}
                sx+=v*X[a];sy+=v*Y[a];sz+=v*(a>=6);ss+=v;
            }
            if(ss!=L||(sx|sy|sz)%8){puts("ERROR witness");exit(2);}
            return true;
        }
    }
    return false;
}
int I,J,K;
bool cut(const V&hi,V&w){
    if(partial(I,J,hi,w)||partial(I,K,hi,w))return true;
    // At cap 9 every locally 8-free site uses at least three tags;
    // at cap 8 it uses at least two. A cap-9 site is incompatible
    // with every other mixed site.
    for(int u=0;u<10;u++)if(hi[u]>=9)
        for(int v=0;v<10;v++)if(v!=u&&(v==I||v==J||v==K||hi[v]>=8)){
            if(partial(u,v,hi,w)){
                w[u]=9;
                if(v!=I&&v!=J&&v!=K)w[v]=max(8,w[v]);
                return true;
            }
        }
    // A further forced mixed site cannot have partial edges to both
    // endpoints of an incompatible pair. Combine two monotone cuts.
    for(int u=0;u<10;u++)if(u!=I&&u!=J&&u!=K&&hi[u]>=8){
        V a,b;
        if(partial(I,u,hi,a)&&(partial(J,u,hi,b)||partial(K,u,hi,b))){
            for(int v=0;v<10;v++)w[v]=max(a[v],b[v]);
            w[u]=max(w[u],8);return true;
        }
    }
    return false;
}
U countbox(const V&lo,const V&hi){
    U a[48]={1},b[48];
    int rem=47;for(int x:lo)rem-=x;
    for(int i=0;i<10;i++){
        U z=0;int d=hi[i]-lo[i];
        for(int j=0;j<=rem;j++){
            z+=a[j];if(j>d)z-=a[j-d-1];b[j]=z;
        }
        copy(b,b+rem+1,a);
    }
    return a[rem];
}
U nodes,leaves,profiles;
auto beginTime=chrono::steady_clock::now();
bool timeout=false;
void dfs(V lo,V hi){
    if(timeout)return;
    nodes++;
    if((nodes&32767)==0 &&
       chrono::duration<double>(chrono::steady_clock::now()-beginTime).count()>239){
        timeout=true;return;
    }
    int l=0,h=0;for(int v:lo)l+=v;for(int v:hi)h+=v;
    if(l>47||h<47)return;
    for(int v=0;v<10;v++){
        int a=lo[v],b=hi[v];
        lo[v]=max(a,47-(h-b));hi[v]=min(b,47-(l-a));
    }
    V w;
    if(!cut(hi,w)){
        leaves++;profiles+=countbox(lo,hi);return;
    }
    // Disjoint partition by the first failed witness threshold.
    array<int,10> ord{};int n=0;
    for(int v=0;v<10;v++)if(w[v]>lo[v])ord[n++]=v;
    sort(ord.begin(),ord.begin()+n,[&](int a,int b){
        return (w[a]-lo[a])*(hi[b]-lo[b]+1)<(w[b]-lo[b])*(hi[a]-lo[a]+1);
    });
    for(int j=0;j<n;j++){
        int v=ord[j],old=hi[v];hi[v]=w[v]-1;
        dfs(lo,hi);hi[v]=old;lo[v]=w[v];
    }
}
int main(){
    bot=new Plane(0,6,1);top=new Plane(6,4,-1);
    int done=0,nonempty=0;U total=0,maxcnt=0,allnodes=0,allleaves=0;
    for(I=0;I<10;I++)for(J=0;J<10;J++)for(K=J+1;K<10;K++){
        if(J==I||K==I)continue;
        array<int,3>a={I,J,K},b={refl[I],min(refl[J],refl[K]),max(refl[J],refl[K])};
        if(a>b)continue;
        V lo{},hi;hi.fill(9);lo[4]=lo[5]=1;lo[I]=lo[J]=lo[K]=2;
        nodes=leaves=profiles=0;dfs(lo,hi);
        if(timeout){
            printf("BUDGET incomplete wedge %d %d %d; partial nodes %llu\n",I,J,K,(unsigned long long)nodes);
            goto endloop;
        }
        done++;nonempty+=(profiles>0);int orbit=1+(a!=b);
        total+=orbit*profiles;maxcnt=max(maxcnt,profiles);allnodes+=nodes;allleaves+=leaves;
        if(done<=5||done%20==0)
            printf("wedge %d %d %d: leaves %llu profiles %llu; finished %d\n",I,J,K,
                   (unsigned long long)leaves,(unsigned long long)profiles,done);
    }
endloop:
    printf("completed reflection-orbit representatives %d, nonempty %d, nodes %llu, leaves %llu, "
           "sum of surviving (wedge,capacities) incidences incl reflections %llu, largest wedge %llu, seconds %.2f\n",
           done,nonempty,(unsigned long long)allnodes,(unsigned long long)allleaves,
           (unsigned long long)total,(unsigned long long)maxcnt,
           chrono::duration<double>(chrono::steady_clock::now()-beginTime).count());
}
'''
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/'wedges.cpp').write_text(src)
    subprocess.run([shutil.which('c++'),'-O3','-std=c++17',
                    str(p/'wedges.cpp'),'-o',str(p/'wedges')],check=True)
    subprocess.run([str(p/'wedges')],check=True,timeout=260)
```
