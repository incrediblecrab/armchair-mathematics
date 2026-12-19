```python
import subprocess, tempfile
from pathlib import Path

# Only these turn-4 templates had even one admissible scale-16 light.
data = """19 49 35 50 768 1452
22 21 7 19 544 612
7 11 13 14 48 204
19 21 25 49 544 15
38 42 35 50 768 31
19 35 37 52 768 8
"""
src = r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std;
using U=uint64_t;
const int unit=0x111111, m4=3*unit, m8=7*unit;
struct E{int s,l;}; E tab[5][256];
int p[4],m,want,cap[10],cols[4],id;
unsigned char hit[14][1<<17];
vector<int> cand[4],lights;
int packed4(int c){
    int a=0;
    for(int i=0;i<6;++i)a|=((c>>(3*i))&3)<<(4*i);
    return a;
}
struct Bits{U a=0,b=0,c=0;};
Bits all,allowed[1024],base[16][32];
inline void meet(Bits &a,Bits b){a.a&=b.a;a.b&=b.b;a.c&=b.c;}
inline bool nonempty(Bits v){return (v.a|v.b|v.c)!=0;}
vector<int> boxes;
int top[32],raw[4],X[16];
short info[1<<23]; // -1 if outside the box, otherwise weight and tight basis indices
long long H4,H4ext,H8,boxesBy[4],pref[5],localN;
void extend(int d,Bits live){
    if(d==4){
        ++H8;++localN;
        U w[]={live.a,live.b,live.c};
        for(int i=0;i<3;++i)while(w[i]){
            int k=64*i+__builtin_ctzll(w[i]);++boxesBy[__builtin_popcount(boxes[k])];
            w[i]&=w[i]-1;
        }
        return;
    }
    int b=1<<d;
    for(int v=0;v<32;++v){
        Bits t=live;
        for(int z=0;z<b&&nonempty(t);++z){
            X[b+z]=X[z]^v;
            meet(t,base[b+z][X[b+z]]);
        }
        if(nonempty(t)){++pref[d+1];extend(d+1,t);}
    }
}
void coeff(int d,int s,int l,int parity,int tight){
    if(d<4){
        int i=d+6,cap8=2*cap[i]+1;
        for(int j=0;j<=cap8;++j){
            coeff(d+1,s,l+j,parity|((j&1)<<d),tight|((j==cap8)<<i));
            s=(s+raw[d])&m8;
        }
    }else if(parity){
        for(int x=0;x<32;++x){
            int a=info[s^top[x]];
            if(a<0)continue;
            int len=l+(a>>6);
            if(len==8||len==40)meet(base[parity][x],allowed[tight|(a&63)]);
        }
    }
}
void heavy(int n){
    for(int c:lights){
        bool ok=true;
        for(int i=0;i<n&&ok;++i){
            auto [s,l]=tab[4][i];ok=!hit[l+1][(s+c)&(3*37449)];
        }
        if(!ok)continue;
        ++H4;localN=0;
        for(int i=0;i<4;++i){
            raw[i]=packed4(cols[i]);
            int w=0;for(int j=0;j<6;++j)w+=(raw[i]>>(4*j))&3;
            // Each negative barycentric column must sum to -1 modulo 8.
            if((w&7)!=7) raw[i]^=4<<20;
        }
        for(auto &row:base)for(auto &cell:row)cell=all;
        coeff(0,0,0,0,0);
        extend(0,all);
        H4ext+=localN!=0;
        return;
    }
}
void dfs(int d,int n){
    if(d==4){heavy(n);return;}
    for(int c:cand[d]){
        int step=0;bool bad=false;
        for(int j=1;j<=cap[d+6]&&!bad;++j){
            step=(step+c)&(3*37449);
            for(int i=0;i<n;++i){
                auto a=tab[d][i];int s=(step+a.s)&(3*37449),l=a.l+j;
                if(hit[l][s]){bad=true;break;}
                tab[d+1][n*j+i]={s,l};
            }
        }
        if(!bad){copy_n(tab[d],n,tab[d+1]);cols[d]=c;dfs(d+1,n*(cap[d+6]+1));}
    }
}
int main(){
    for(int b=0;b<1024;++b)if(__builtin_popcount(b)<=3)boxes.push_back(b);
    for(int t=0;t<1024;++t){
        U w[3]={},f[3]={};
        for(unsigned j=0;j<boxes.size();++j){
            U bit=U(1)<<(j%64);f[j/64]|=bit;
            if(t&boxes[j])w[j/64]|=bit;
        }
        allowed[t]={w[0],w[1],w[2]};all={f[0],f[1],f[2]};
    }
    for(int x=0;x<32;++x){
        int y=x|(__builtin_parity(x)<<5);
        for(int i=0;i<6;++i)top[x]|=(((y>>i)&1)*4)<<(4*i);
    }
    while(scanf("%d%d%d%d%d%d",p,p+1,p+2,p+3,&m,&want)==6){
        for(int i=0;i<10;++i)cap[i]=3-((m>>i)&1);
        for(int a=0;a<(1<<18);++a){
            int c=0,w=0,t=0;bool ok=true;
            for(int i=0;i<6;++i){
                int v=(a>>(3*i))&7,lim=2*cap[i]+1;
                c|=v<<(4*i);w+=v;ok&=v<=lim;t|=(v==lim)<<i;
            }
            info[c]=ok?(w*64+t):-1;
        }
        for(auto &v:cand)v.clear();
        lights.clear();
        for(int a=0;a<4096;++a){
            int c=0,par=0,wt=0;bool ok=true;
            for(int i=0;i<6;++i){
                int v=(a>>(2*i))&3;
                c|=v<<(3*i);par|=(v&1)<<i;wt+=v;ok&=v<=cap[i];
            }
            for(int l=0;l<=13;++l)hit[l][c]=ok&&(l+wt==4||l+wt==20);
            if(wt%4==3){
                lights.push_back(c);
                for(int j=0;j<4;++j)if(par==p[j])cand[j].push_back(c);
            }
        }
        H4=H4ext=H8=0;fill_n(boxesBy,4,0);fill_n(pref,5,0);
        dfs(0,1);
        if(H4!=want)return 2;
        printf("p=%d,%d,%d,%d mediumMask=%d heavy4=%lld extensible=%lld heavy8=%lld boxes[0..3]=",p[0],p[1],p[2],p[3],m,H4,H4ext,H8);
        for(auto v:boxesBy)printf(" %lld",v);
        printf(" surviving prefixes:");for(int i=1;i<=4;++i)printf(" %lld",pref[i]);
        puts("");fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    w=Path(d)
    (w/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","s"],cwd=w,check=True)
    subprocess.run(["./s"],input=data,text=True,cwd=w,check=True,timeout=270)
```
