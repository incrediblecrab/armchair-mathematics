```python
from pathlib import Path
import tempfile, subprocess, shutil

d = Path(tempfile.mkdtemp(prefix="rank4-egz-"))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;
using W=uint64_t;
int wt(int x){return __builtin_popcount((U)x);}
int lb(int x){return __builtin_ctz((U)x);}
W pack(int x){W r=0;for(int j=0;j<5;j++)r|=W((x>>j)&1)<<(9*j);return r;}
int bits(W x,int b){int r=0;for(int j=0;j<5;j++)r|=((x>>(9*j+b))&1)<<j;return r;}
unsigned short tr[16][65536], zs[512][28];
int pts[6][8]={{1,2,3,4,5,6,7,8},{1,2,3,4,5,6,8,9},{2,3,4,5,6,7,8,9},
 {1,2,4,5,6,8,9,10},{1,4,5,6,7,8,9,10},{4,5,6,7,8,9,10,11}};

bool solve(const U *bad, int *val, int *span,int n){
    if(n==16)return true;
    int pivot=-1, best=33;
    U choices=0;
    for(int k=1;k<16;k++)if(val[k]<0){
        U a=~U(0);
        for(int i=0;i<n;i++){
            int t=span[i], v=val[t];
            U b=bad[k^t];
            if(b==~U(0))continue;
            U lo=tr[v&15][b&65535],hi=tr[v&15][b>>16];
            a&=(v&16)?((lo<<16)|hi):((hi<<16)|lo);
            if(!a)return false;
        }
        int sz=__builtin_popcount(a);
        if(sz<best){best=sz;pivot=k;choices=a;}
    }
    for(int i=0;i<n;i++)span[n+i]=span[i]^pivot;
    while(choices){
        int v=__builtin_ctz(choices);choices&=choices-1;
        for(int i=0;i<n;i++)val[span[n+i]]=v^val[span[i]];
        if(solve(bad,val,span,2*n))return true;
        for(int i=n;i<2*n;i++)val[span[i]]=-1;
    }
    return false;
}

int main(){
    for(int v=0;v<16;v++)for(int s=1;s<65536;s++)
        tr[v][s]=tr[v][s&(s-1)]|(1u<<(lb(s)^v));
    for(int o=0;o<6;o++){
        int P[9]={}, freebit[9]={}, basis[5]={}, nf=0;
        for(int i=0;i<8;i++){
            P[i]=pts[o][i];int t=P[i];
            while(t && basis[lb(t)])t^=basis[lb(t)];
            if(t)basis[lb(t)]=t;else freebit[i]=1<<nf++;
        }
        assert(nf==4);
        int px[512]={},key[512]={},X[16]={};
        W ps[512]={};
        vector<int> ys[2][16];
        for(int m=0;m<512;m++){
            if(m){int i=lb(m),s=m&(m-1);
                px[m]=px[s]^P[i];key[m]=key[s]|freebit[i];
                ps[m]=ps[s]+pack(P[i]);}
            ys[wt(m)%2][px[m]].push_back(m);
            if(!(wt(m)%2)&&!px[m])X[key[m]]=m;
        }
        for(int f=0;f<512;f++)for(int w=0;w<28;w++){
            unsigned s=0;
            for(int z=0;z<512;z++)if(!(f&z)&&(w+4*wt(z)==8||w+4*wt(z)==40))
                s|=1u<<px[z];
            zs[f][w]=s;
        }
        U even[16]={};
        for(int k=0;k<16;k++){
            int x=X[k],v=bits(ps[x],1);
            for(int z=0;z<512;z++)if(!(x&z&256) &&
                    (wt(x)+2*wt(z)==4||wt(x)+2*wt(z)==20))
                even[k]|=1u<<(v^px[z]);
        }
        long long rem=0, hist[10][3]={};
        int example[10]={};
        for(int a=0;a<(1<<20);a++){
            int us[16]={};W up[16]={};
            bool alive=true;
            for(int k=1;k<16;k++){
                int v=(a>>(5*lb(k)))&31;
                us[k]=us[k&(k-1)]^v;
                if((even[k]>>us[k])&1){alive=false;break;}
                up[k]=up[k&(k-1)]+pack(v);
            }
            if(!alive || (even[0]&1))continue;
            rem++;
            // t=0 nominal (also the light-drop case), t=1 drops the
            // marked capacity 5->4, t=2..9 drop one capacity 7->6.
            U covered[10][16]={};
            for(int k=1;k<16;k++){
                int x=X[k];W sa=ps[x]+2*up[k];
                int v=bits(sa,1);
                if(v&16)continue;
                for(int y:ys[(wt(x)/2)%2][v]){
                    int w=wt(x)+2*wt(y);
                    W raw=sa+2*ps[y]+4*up[key[y]];
                    int carry=bits(raw,2), f=y&256;
                    for(int t=0;t<10;t++){
                        int ban=f;
                        if(t==1)ban|=x&256;
                        if(t>=2)ban|=x&y&(1<<(t-2));
                        U s=tr[carry&15][zs[ban][w]];
                        covered[t][k]|=s<<(carry&16);
                    }
                }
            }
            for(int t=0;t<10;t++){
                U bad[16];bool full=false;
                for(int k=0;k<16;k++){bad[k]=~covered[t][k];if(!bad[k])full=true;}
                if(full){hist[t][0]++;continue;}
                int val[16],span[16]={};fill(val,val+16,-1);val[0]=0;
                if(!solve(bad,val,span,1)){hist[t][1]++;continue;}
                hist[t][2]++;
                if(!example[t]++){
                    int h=0;for(int j=0;j<4;j++)h|=val[1<<j]<<(5*j);
                    printf("first surviving heavy lift orbit=%d template=%d a=%d h=%d\n",o,t,a,h);
                }
            }
        }
        printf("orbit=%d mod4 survivors=%lld; rows=(full mask, incompatible masks, admits heavy avoider)\n",o,rem);
        for(int t=0;t<10;t++)printf("  %d: %lld %lld %lld\n",t,hist[t][0],hist[t][1],hist[t][2]);
        fflush(stdout);
    }
}
'''
(d/"s.cpp").write_text(src)
cxx = shutil.which("c++") or shutil.which("g++")
subprocess.run([cxx,"-O3","-std=c++17",str(d/"s.cpp"),"-o",str(d/"screen")],check=True)
print("workspace",d,flush=True)
subprocess.run([str(d/"screen")],check=True,timeout=265)
```
