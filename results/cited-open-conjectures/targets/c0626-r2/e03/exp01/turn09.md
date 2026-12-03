```python
import subprocess, tempfile
from pathlib import Path

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint32_t;
using V=uint64_t;
struct Row { V w; int pos; U bit; };
static unsigned char reach[32][1<<18];
vector<Row> rows;
int par[32],spread[512],w[9],a;
U kernels[1024],ones[1024];
V guard;
void row(){
    int p=0, pos=0, u=0;
    V pack=0;
    bool heavy=true;
    for(int j=0;j<9;j++){
        p|=(w[j]&1)<<j;
        pos|=(w[j]>0)<<j;
        pack|=V(w[j])<<(5*j);
        if(w[j]>7)heavy=false;
        else u|=(w[j]/2)<<(2*j);
    }
    int q=((p>>2)&1)|(((p>>4)&1)<<1)|(((p>>6)&7)<<2);
    if(par[q]>=0&&par[q]!=p)abort();
    par[q]=p;
    rows.push_back({pack,pos,1u<<q});
    if(heavy)reach[q][u]=1;
}
void make(int L){
    for(int s=0;s<=18;s++)for(int t=0;t<=18;t++)for(int u=0;u<=18;u++){
        int r=L-s-t-u;
        if(r<0||r>27||(s+u)%8||(t+u)%8)continue;
        for(int c=max(0,r-18);c<=min(9,r);c++)
        for(int b=max(0,r-c-9);b<=min(9,r-c);b++)
        for(int d=max(0,s-9);d<=min(9,s);d++)
        for(int e=max(0,t-9);e<=min(9,t);e++)
        for(int g=max(0,u-9);g<=min(9,u);g++){
            if((b+a*c+d+e+g)%8)continue;
            int v[]={r-b-c,b,c,s-d,d,t-e,e,u-g,g};
            copy(v,v+9,w);
            row();
        }
    }
}
int main(){
    for(int j=0;j<9;j++)guard|=V(16)<<(5*j);
    for(int s=0;s<512;s++)for(int j=0;j<9;j++)if(s>>j&1)spread[s]|=1<<(2*j);
    for(int b=0;b<1024;b++)for(int q=0;q<32;q++){
        int value=__builtin_parity(q&b)+2*__builtin_parity(q&(b>>5));
        if(!value)kernels[b]|=1u<<q;
        if(value==1)ones[b]|=1u<<q;
    }
    for(a=2;a<=4;a++){
        rows.clear();fill(par,par+32,-1);
        for(auto &r:reach)fill(r,r+(1<<18),0);
        make(8);make(24);
        for(auto &r:reach)for(int j=0;j<9;j++){
            int d=1<<(2*j);
            for(int k=0;k<(1<<18);k++)if(k&(3*d))r[k]|=r[k-d];
        }
        long long profiles=0,hmaps=0,extrasets=0,tests=0;
        for(int u=0;u<(1<<18);u++){
            if(reach[0][u])continue;
            int n=0,nz=0;
            for(int j=0;j<9;j++){
                int v=(u>>(2*j))&3;
                n+=2*v;nz|=(v>0)<<j;
            }
            if(n+18<47)continue;
            for(int o=0;o<512;o++){
                int H=n+__builtin_popcount(o),e=47-H,occupied=nz|o;
                if(e<0||e>__builtin_popcount(occupied)||!(occupied&4))continue;
                U can=0;
                for(int q=1;q<32;q++)if(par[q]>=0){
                    int diff=par[q]&~o;
                    if(!(diff&~nz)&&reach[q][u-spread[diff]])can|=1u<<q;
                }
                int viable[1024],nv=0;
                for(int b=0;b<1024;b++)if(!(kernels[b]&can))viable[nv++]=b;
                if(!nv)continue;
                ++profiles;hmaps+=nv;
                V h=0,limit=0;
                int hs[9];
                for(int j=0;j<9;j++){
                    hs[j]=2*((u>>(2*j))&3)+((o>>j)&1);
                    h|=V(hs[j])<<(5*j);
                    limit|=V(hs[j]+(hs[j]>0))<<(5*j);
                }
                U tab[2][512]={};
                for(auto &r:rows){
                    if((((limit|guard)-r.w)&guard)!=guard)continue;
                    V miss=~((h|guard)-r.w)&guard;
                    int F=0;
                    while(miss){int bit=__builtin_ctzll(miss);F|=1<<(bit/5);miss&=miss-1;}
                    int t=__builtin_parity(F);
                    tab[t][F]|=r.bit;
                    int optional=r.pos&occupied&~F;
                    while(optional){
                        int j=optional&-optional;
                        tab[1-t][F|j]|=r.bit;
                        optional-=j;
                    }
                }
                if(tab[0][0]!=can)abort();
                for(int j=1;j<512;j*=2)for(int base=0;base<512;base+=2*j)
                    for(int i=base;i<base+j;i++)
                        for(int v=0;v<=1;v++)tab[v][i+j]|=tab[v][i];
                for(int E=occupied;;E=(E-1)&occupied){
                    if(__builtin_popcount(E)==e){
                        ++extrasets;
                        for(int z=0;z<nv;z++){
                            ++tests;
                            int b=viable[z];
                            if(!(tab[0][E]&kernels[b])&&!(tab[1][E]&ones[b])){
                                printf("SURVIVOR a=%d heavy=",a);
                                for(int j:hs)printf("%d,",j);
                                printf(" extra_mask=%d map_low=%d map_high=%d\n",E,b&31,b>>5);
                                return 0;
                            }
                        }
                    }
                    if(!E)break;
                }
            }
        }
        printf("common difference a=%d heavy profiles=%lld (heavy,map)=%lld (heavy,E)=%lld exact tests=%lld survivors=0\n",a,profiles,hmaps,extrasets,tests);
        fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'common.cpp'
    p.write_text(src)
    exe=Path(d)/'common'
    subprocess.run(['g++','-O3','-std=c++17',str(p),'-o',str(exe)],check=True)
    subprocess.run([str(exe)],check=True)
```
