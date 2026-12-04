```python
from pathlib import Path
import tempfile, subprocess

# Recover the actual mod-8 columns for the only three templates that survived
# turn 5. Columns are negative barycentric coordinates, in basis order 0..5.
src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
#include <cstdint>
using namespace std;
using Bits=array<uint64_t,3>;
constexpr int M=3*37449, Q=7*0x111111;
int p[4],m,cap[10],col[4],raw[4],top[32],xv[16],lift[4],n4,n8;
int16_t info[1<<23];
unsigned char hit[14][1<<17];
struct E{int s,l;}; E tab[5][256];
vector<int> cand[4],lights,boxes;
Bits all,allow[1024],tests[16][32];
void meet(Bits& a,const Bits& b){for(int i=0;i<3;i++)a[i]&=b[i];}
bool any(const Bits& a){return a[0]|a[1]|a[2];}
void extend(int d,Bits live){
    if(d==4){
        printf("H8 %d",m);
        for(int i=0;i<4;i++){
            int c=raw[i]^top[lift[i]];putchar(' ');
            for(int j=0;j<6;j++)putchar('0'+((c>>(4*j))&7));
        }
        int h[4]={};
        for(unsigned j=0;j<boxes.size();j++)if((live[j/64]>>(j%64))&1)h[__builtin_popcount(boxes[j])]++;
        printf(" | %d %d %d %d\n",h[0],h[1],h[2],h[3]);++n8;
        return;
    }
    for(int x=0;x<32;x++){
        Bits t=live;
        for(int j=0;j<(1<<d)&&any(t);j++){
            int z=(1<<d)+j;
            xv[z]=xv[j]^x;meet(t,tests[z][xv[z]]);
        }
        if(any(t)){lift[d]=x;extend(d+1,t);}
    }
}
void coeff(int d,int s,int l,int parity,int tight){
    if(d==4){
        if(!parity)return;
        for(int x=0;x<32;x++){
            int a=info[s^top[x]];
            if(a<0)continue;
            int k=l+(a>>6);
            if(k==8||k==40)meet(tests[parity][x],allow[tight|(a&63)]);
        }
        return;
    }
    int lim=2*cap[d+6]+1;
    for(int k=0;k<=lim;k++){
        coeff(d+1,s,l+k,parity|((k&1)<<d),tight|((k==lim)<<(d+6)));
        s=(s+raw[d])&Q;
    }
}
void check(int n){
    for(int c:lights){
        bool ok=true;
        for(int i=0;i<n&&ok;i++){
            auto [s,l]=tab[4][i];ok=!hit[l+1][(s+c)&M];
        }
        if(!ok)continue;
        ++n4;
        for(int i=0;i<4;i++){
            raw[i]=0;int w=0;
            for(int j=0;j<6;j++){
                int v=(col[i]>>(3*j))&3;raw[i]|=v<<(4*j);w+=v;
            }
            if((w&7)!=7)raw[i]^=4<<20;
        }
        for(auto& row:tests)for(auto& cell:row)cell=all;
        coeff(0,0,0,0,0);extend(0,all);
        return;
    }
}
void dfs(int d,int n){
    if(d==4){check(n);return;}
    for(int c:cand[d]){
        bool bad=false;int step=0;
        for(int k=1;k<=cap[d+6]&&!bad;k++){
            step=(step+c)&M;
            for(int i=0;i<n;i++){
                auto [s,l]=tab[d][i];s=(s+step)&M;l+=k;
                if(hit[l][s]){bad=true;break;}
                tab[d+1][k*n+i]={s,l};
            }
        }
        if(!bad){copy_n(tab[d],n,tab[d+1]);col[d]=c;dfs(d+1,n*(cap[d+6]+1));}
    }
}
int main(){
    for(int b=0;b<1024;b++)if(__builtin_popcount(b)<=3){
        unsigned j=boxes.size();uint64_t bit=uint64_t(1)<<(j%64);
        all[j/64]|=bit;
        for(int t=0;t<1024;t++)if(b&t)allow[t][j/64]|=bit;
        boxes.push_back(b);
    }
    for(int x=0;x<32;x++){
        int y=x|(__builtin_parity(x)<<5);
        for(int j=0;j<6;j++)top[x]|=(((y>>j)&1)*4)<<(4*j);
    }
    while(scanf("%d%d%d%d%d",p,p+1,p+2,p+3,&m)==5){
        for(int j=0;j<10;j++)cap[j]=3-((m>>j)&1);
        for(int a=0;a<262144;a++){
            int c=0,w=0,t=0;bool ok=true;
            for(int j=0;j<6;j++){
                int v=(a>>(3*j))&7,lim=2*cap[j]+1;
                c|=v<<(4*j);w+=v;t|=(v==lim)<<j;ok&=v<=lim;
            }
            info[c]=ok?w*64+t:-1;
        }
        for(auto& v:cand)v.clear();
        lights.clear();
        for(int a=0;a<4096;a++){
            int c=0,w=0,par=0;bool ok=true;
            for(int j=0;j<6;j++){
                int v=(a>>(2*j))&3;c|=v<<(3*j);w+=v;
                par|=(v&1)<<j;ok&=v<=cap[j];
            }
            for(int l=0;l<=13;l++)hit[l][c]=ok&&(l+w==4||l+w==20);
            if(w%4==3){
                lights.push_back(c);
                for(int d=0;d<4;d++)if(par==p[d])cand[d].push_back(c);
            }
        }
        n4=n8=0;dfs(0,1);printf("template %d checked %d survived %d\n",m,n4,n8);
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    w=Path(d)
    (w/"h.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","h.cpp","-o","h"],cwd=w,check=True)
    subprocess.run(["./h"],cwd=w,text=True,input="19 49 35 50 768\n19 21 25 49 544\n38 42 35 50 768\n",check=True,timeout=265)
```
