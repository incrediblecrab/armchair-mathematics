```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using namespace std;
constexpr int U=1<<18;
static unsigned char reach[32][U];
int a,w[9],par[32],spread[512],xs[9]={0,1,0,0,1,0,1,0,1};
long long rows[2];
void gen(int i,int rem,int x,int y,int z,int L){
    if(i==9){
        if(rem || ((x|y|z)&7))return;
        int p=0,u=0;
        for(int j=0;j<9;j++){p|=(w[j]&1)<<j;u|=(w[j]/2)<<(2*j);}
        int q=(p>>2&1)|((p>>4&1)<<1)|((p>>6&7)<<2);
        if(par[q]>=0 && par[q]!=p)abort();
        par[q]=p; reach[q][u]=1; rows[L==24]++;
        return;
    }
    for(int k=max(0,rem-7*(8-i));k<=min(rem,7);k++){
        w[i]=k;
        gen(i+1,rem-k,x+k*xs[i],y+k*(i==3||i==4||i>=7),z+k*(i>=5),L);
    }
}
int main(){
    vector<uint32_t>K;
    set<uint32_t> distinct;
    for(int l=1;l<32;l++)for(int m=l+1;m<32;m++){
        uint32_t mask=0;
        for(int q=0;q<32;q++)if(!__builtin_parity(q&l)&&!__builtin_parity(q&m))mask|=1u<<q;
        distinct.insert(mask);
    }
    K.assign(distinct.begin(),distinct.end());
    for(int s=0;s<512;s++)for(int j=0;j<9;j++)if(s>>j&1)spread[s]|=1<<(2*j);
    for(a=2;a<=4;a++){
        xs[2]=a; fill(par,par+32,-1); rows[0]=rows[1]=0;
        for(auto &r:reach)fill(r,r+U,0);
        gen(0,8,0,0,0,8); gen(0,24,0,0,0,24);
        for(auto &r:reach)for(int j=0;j<9;j++){
            int d=1<<(2*j);
            for(int k=0;k<U;k++)if((k>>(2*j))&3)r[k]|=r[k-d];
        }
        long long profiles[64]={},surv[64]={},pairs[64]={};
        for(int u=0;u<U;u++){
            if(reach[0][u])continue;
            int n=0,nonzero=0;
            for(int j=0;j<9;j++){int t=(u>>(2*j))&3;n+=2*t;nonzero|=(t>0)<<j;}
            if(n+18<47)continue;
            for(int o=0;o<512;o++){
                int h=n+__builtin_popcount(o);
                if(h>47||h+max(3,__builtin_popcount(o|nonzero))<47)continue;
                profiles[h]++;
                uint32_t can=0;
                for(int q=1;q<32;q++)if(par[q]>=0){
                    int diff=par[q]&~o;
                    if(!(diff&~nonzero) && reach[q][u-spread[diff]])can|=1u<<q;
                }
                int t=0;
                for(auto ker:K)t+=!(ker&can);
                if(t){surv[h]++;pairs[h]+=t;}
            }
        }
        printf("a=%d projected rows with heavy-only caps <=7: %lld,%lld; kernels %zu\n",a,rows[0],rows[1],K.size());
        for(int h=38;h<=47;h++)printf("H=%d no-even %lld surviving profiles %lld (profile,kernel) %lld\n",h,profiles[h],surv[h],pairs[h]);
        fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"screen.cpp"
    p.write_text(src)
    exe=Path(d)/"screen"
    subprocess.run(["g++","-O3","-std=c++17",str(p),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True)
```
