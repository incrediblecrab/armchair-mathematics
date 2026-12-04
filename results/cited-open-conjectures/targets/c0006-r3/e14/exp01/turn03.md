```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
using namespace std;
using U=uint32_t;
using I=long long;
constexpr int N=20;
int w[N],cnt[4],ok[1024][11];
I words,wordsok,pcuts,fcuts,hist[21],excHist[9],pairwords,paircuts;
I firstcuts[9],linkcuts[9],placements[9];
unsigned allowedJ[9][9],allowedD[9][9];
int maxspan[9][9];
int pop(U x){return __builtin_popcount(x);}

// Rows are in linear order. Only L>=6 is forbidden.
bool ap(const U *b,int n){
    int R[22];
    fill(R,R+n,1);
    for(int i=n-2;i>=0;i--){
        int L=1;
        for(int j=i+1;j<n;j++)if(b[i]&(1u<<j)){
            int old=L;
            L=max(L,1+R[j]); R[j]=max(R[j],1+old);
            if(L>=6)return true;
        }
    }
    return false;
}
bool rotap(const U *b,int n,int cut){
    U a[22]={},all=(1u<<n)-1;
    for(int i=0;i<n;i++){
        U z=b[(i+cut)%n];
        a[i]=((z>>cut)|(z<<(n-cut)))&all;
    }
    return ap(a,n);
}

void links(const U *b,int cut,int e0){
    // Full base clockwise order: anchor, then the 20 red neighbours.
    // cut=20 puts the anchor first; cut=0 puts it last.
    int start=cut==20?0:cut+1, p=(21-start)%21;
    if(p>8)return;
    for(int E=0;E<=8;E+=2)if(p<=E && e0<=E)++firstcuts[E];
    U rows[21]={};
    for(int i=0;i<21;i++){
        int q=(start+i)%21;
        if(!q)continue;
        U z=b[q-1]<<1;
        rows[i]=((z>>start)|(z<<(21-start)))&((1u<<21)-1);
    }
    bool any[9]={};
    for(int t=0;t<=21;t++){
        int p1=p+(t<=p);
        // Insert a single blue neighbour x in linear slot t. Every
        // common red neighbour of the two ends lies on just one arc.
        U side[2]={},base[22]={},low=(1u<<t)-1;
        for(int i=0;i<21;i++){
            int u=i+(i>=t);
            base[u]=(rows[i]&low)|((rows[i]&~low)<<1);
            if(i!=p){
                bool forward=t>p ? (p<i && i<t) : (i>p || i<t);
                side[!forward]|=1u<<u;
            }
        }
        int j=pop(side[0]);
        for(int s=0;s<2;s++){
            U a[22];copy(base,base+22,a);
            U z=side[s]|(1u<<p1); a[t]=z;
            for(U rem=z;rem;rem&=rem-1)a[__builtin_ctz(rem)]|=1u<<t;
            // All vertices before the first tight anchor must be high.
            int E0=0;
            for(int i=0;i<22;i++)E0+=max(int(i<p1),pop(a[i])-7);
            if(E0>8 || ap(a,22))continue;
            for(int E=0;E<=8;E+=2)if(E0<=E){
                any[E]=true; ++placements[E];
                allowedJ[E][p1]|=1u<<j;
                int d=abs(p1-t);
                // Six other blue neighbours have not yet been inserted.
                // Only report the number of red neighbours on the covered arc
                // and the separation in this *partial* 22-vertex order.
                allowedD[E][p1]|=1u<<min(d,22-d);
                maxspan[E][p1]=max(maxspan[E][p1],pop(side[s]));
            }
        }
    }
    for(int E=0;E<=8;E+=2)linkcuts[E]+=any[E];
}

void visit(int i){
    if(i<N){
        for(int a=0;a<4;a++)if(cnt[a]<5 && (!a || cnt[a]<cnt[a-1])){
            w[i]=a; ++cnt[a]; visit(i+1); --cnt[a];
        }
        return;
    }
    ++words;
    U b[N]={};
    int pos[4][4]={},mask[4][4]={};
    for(int j=0;j<N;j++){
        for(int a=0;a<4;a++)if(a!=w[j]){
            int l=min(a,w[j]),h=max(a,w[j]);
            mask[l][h]|=(w[j]==h)<<pos[l][h]++;
        }
        for(int k=0;k<j;k++)if(w[k]>=w[j]){
            b[k]|=1u<<j;b[j]|=1u<<k;
        }
    }
    int exc=0;
    for(U z:b)exc+=max(0,pop(z)-7);
    if(exc>8)return;
    int curs[4][4]={};bool used=false;
    for(int c=0;c<=N;c++){
        bool valid=true;
        for(int l=0;l<4 && valid;l++)for(int h=l+1;h<4;h++)
            if(!ok[mask[l][h]][curs[l][h]]){valid=false;break;}
        if(valid){
            ++pcuts;
            if(!rotap(b,N,c)){
                used=true;++fcuts;++hist[c];++excHist[exc];
                links(b,c,exc);
            }
        }
        if(c<N)for(int a=0;a<4;a++)if(a!=w[c])++curs[min(a,w[c])][max(a,w[c])];
    }
    wordsok+=used;
}
int main(){
    for(U p=0;p<1024;p++)if(pop(p)==5){
        U b[10]={};bool ballot=true;int balance=0;
        for(int i=0;i<10;i++){
            balance+=((p>>i)&1)?-1:1;
            ballot&=balance>=0;
            for(int j=i+1;j<10;j++)if(((p>>i)&1)>=((p>>j)&1)){
                b[i]|=1u<<j;b[j]|=1u<<i;
            }
        }
        bool used=false;
        for(int c=0;c<=10;c++){
            ok[p][c]=!rotap(b,10,c);
            if(ballot && ok[p][c]){used=true;++paircuts;}
        }
        pairwords+=used;
    }
    visit(0);
    printf("two-rank ballot words/cut-marked words passing: %lld %lld\n",pairwords,paircuts);
    printf("four-rank ballot words %lld; after excess<=8 and pair filters %lld cut cases; full DP %lld words %lld cut cases\n",
           words,pcuts,wordsok,fcuts);
    printf("by cut:");for(auto n:hist)printf(" %lld",n);puts("");
    printf("by forced excess:");for(auto n:excHist)printf(" %lld",n);puts("");
    for(int E=8;E>=0;E-=2){
        printf("m=%d first-anchor base cuts %lld; permitting one blue neighbour %lld; placements incl orientations %lld\n",
               98+E/2,firstcuts[E],linkcuts[E],placements[E]);
        for(int p=0;p<=E;p++)printf("  %d vertices before anchor in 22-base: clockwise red-prefix mask 0x%x, partial cyclic distance mask 0x%x, max covered red count %d\n",
                                     p,allowedJ[E][p],allowedD[E][p],maxspan[E][p]);
    }
}
'''
with TemporaryDirectory(prefix="mc6_anchor_",dir=".") as d:
    f=Path(d)/"words.cpp"
    f.write_text(cpp)
    exe=f.with_suffix("").resolve()
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3",str(f),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True,timeout=275)
```
