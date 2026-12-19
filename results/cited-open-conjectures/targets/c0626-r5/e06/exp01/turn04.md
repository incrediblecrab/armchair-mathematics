```python
from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod
from operator import xor
from pathlib import Path
import subprocess
import tempfile

def span(a,b,c):
    return (0,a,b,a^b,c,a^c,b^c,a^b^c)

def dot(a,b):
    return (a&b).bit_count()%2

gl = [span(*t) for t in permutations(range(1,8),3) if reduce(xor,t)]
seen, codes, jobs = set(), [], []
for C in combinations_with_replacement(range(8),9):
    if C in seen or reduce(xor,C) or min(sum(dot(w,c) for c in C) for w in range(1,8))<4:
        continue
    orbit = len(codes)
    codes.append(''.join(map(str,C)))
    images = [tuple(sorted(g[c] for c in C)) for g in gl]
    seen.update(images)
    stab = [g for g,v in zip(gl,images) if v==C]
    cnt = Counter(C)
    F = next(f for f in combinations(range(9),3) if len(set(span(*(C[i] for i in f))))==8)
    B = tuple(i for i in range(9) if i not in F)
    order = B+F
    P = [0,1,2,4,8,16]
    for j in range(3):
        w = next(w for w in range(1,8) if tuple(dot(w,C[i]) for i in F)==tuple(int(k==j) for k in range(3)))
        P.append(sum(dot(w,C[i])<<k for k,i in enumerate(B[1:])))
    marks = [(a,-1) for a in cnt if a==min(g[a] for g in stab)]
    marks += [(a,b) for a,b in product(cnt,repeat=2) if (a!=b or cnt[a]>1)
              and (a,b)==min((g[a],g[b]) for g in stab)]
    for a,b in marks:
        cap = [7]*9
        i = C.index(a)
        cap[order.index(i)] = 4 if b<0 else 5
        if b>=0:
            j = next(j for j in range(9) if j!=i and C[j]==b)
            cap[order.index(j)] = 6
        jobs.append((orbit,int(b>=0),*P,*cap))
assert len(codes)==6 and len(jobs)==60

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
using namespace std;
using U=uint32_t;
using W=uint64_t;
U bit(int n){return U(1)<<n;}
U tr(U x,int d){
    if(d&1)x=((x&0x55555555u)<<1)|((x>>1)&0x55555555u);
    if(d&2)x=((x&0x33333333u)<<2)|((x>>2)&0x33333333u);
    if(d&4)x=((x&0x0f0f0f0fu)<<4)|((x>>4)&0x0f0f0f0fu);
    if(d&8)x=((x&0x00ff00ffu)<<8)|((x>>8)&0x00ff00ffu);
    if(d&16)x=(x<<16)|(x>>16);
    return x;
}
static U tab[512][7][32];
static W base[41][512],dp[41][512],hit[4][512];
static int spread[32],pos[5][32768],negv[4][32768];
static uint16_t srcword[512][512];
static long long stats[6][2][10];
static int maxleft[2][4],example[2][4];
int main(){
    for(int v=0;v<32;v++)for(int j=0;j<5;j++)
        spread[v]|=((v>>j)&1)<<(3*j);
    for(int v=0;v<32768;v++)for(int j=0;j<5;j++){
        int x=(v>>(3*j))&7;
        for(int r=1;r<=4;r++)pos[r][v]|=((r*x)&7)<<(3*j);
        for(int r=1;r<=3;r++)negv[r][v]|=((-r*x)&7)<<(3*j);
    }
    for(int a=0;a<512;a++)for(int w=0;w<512;w++)for(int j=0;j<3;j++)
        srcword[a][w]|=((((w>>(3*j))&7)-((a>>(3*j))&7))&7)<<(3*j);
    int id=-1,o,t,P[9],cap[9],prev=-1;
    while(scanf("%d%d",&o,&t)==2){
        ++id;
        for(int &v:P)assert(scanf("%d",&v)==1);
        for(int &v:cap)assert(scanf("%d",&v)==1);
        if(o!=prev){
            int sig[512]={};
            for(int s=1;s<512;s++)sig[s]=sig[s&(s-1)]^P[__builtin_ctz(s)];
            for(int A=0;A<512;A++){
                U weights[11]={};
                for(int s=A;;s=(s-1)&A){
                    weights[__builtin_popcount(s)]|=bit(sig[s]);
                    if(!s)break;
                }
                for(int l=0;l<=6;l++){
                    U v=weights[10-l]|(l<=2?weights[2-l]:0u);
                    for(int c=0;c<32;c++)tab[A][l][c]=tr(v,c);
                }
            }
            prev=o;
        }
        auto &st=stats[o][t];
        st[0]++;
        memset(base,0,sizeof(base));
        for(int v=0;v<32768;v++){
            int s=0;bool ok=true;
            for(int j=0;j<5;j++){
                int x=(v>>(3*j))&7;s+=x;
                if(x>cap[1+j])ok=false;
            }
            if(ok)for(int z=0;z<=cap[0] && z+s<=40;z++)
                base[s+z][v>>6]|=W(1)<<(v&63);
        }
        int mark=int(min_element(cap,cap+9)-cap);
        bool ok[8][32];
        for(auto &row:ok)fill(row,row+32,true);
        for(int z=0;z<64;z++){
            int y[3]={z&3,(z>>2)&3,z>>4};
            int m=(y[0]&1)+2*(y[1]&1)+4*(y[2]&1);
            for(int x=0;x<32;x++){
                int u[9]={},s=0;
                for(int i=0;i<3;i++){u[6+i]=y[i];s+=y[i];}
                for(int j=0;j<5;j++){
                    int v=2*((x>>j)&1);
                    for(int i=0;i<3;i++)v+=y[i]*((P[6+i]>>j)&1);
                    s+=u[1+j]=(-v)&3;
                }
                u[0]=(-s)&3;
                if((s+u[0]==4 || s+u[0]==20) && u[mark]<=2)ok[m][x]=false;
            }
        }
        for(int mid=0;mid<32768;mid++){
            int d[3]={mid&31,(mid>>5)&31,mid>>10},xx[8]={};
            bool live=true;
            for(int m=0;m<8;m++){
                if(m)xx[m]=xx[m&(m-1)]^d[__builtin_ctz(m)];
                if(!ok[m][xx[m]]){live=false;break;}
            }
            if(!live)continue;
            st[1]++;
            int lab[3][5];
            for(int i=0;i<3;i++)for(int j=0;j<5;j++)
                lab[i][j]=((P[6+i]>>j)&1)+2*((d[i]>>j)&1);
            U good[8];fill(good,good+8,~U(0));
            for(int z=0;z<64;z++){
                int y[3]={z&3,(z>>2)&3,z>>4};
                int s=y[0]+y[1]+y[2],carry=0,A=0;
                for(int i=0;i<3;i++)if(y[i]+4<=cap[6+i])A|=1<<(6+i);
                for(int j=0;j<5;j++){
                    int v=y[0]*lab[0][j]+y[1]*lab[1][j]+y[2]*lab[2][j];
                    int u=(-v)&3;
                    carry|=(((v+u)>>2)&1)<<j;
                    s+=u;
                    if(u+4<=cap[1+j])A|=1<<(1+j);
                }
                int u=(-s)&3;
                if(u+4<=cap[0])A|=1;
                int m=(y[0]&1)+2*(y[1]&1)+4*(y[2]&1);
                good[m]&=~tab[A][(s+u)/4][carry];
                if(!good[m] || (!m && !(good[0]&1))){live=false;break;}
            }
            if(!live)continue;
            bool hasTop=false;
            for(U q=good[1];q;q&=q-1){
                int h0=__builtin_ctz(q);
                for(U r=good[2]&tr(good[3],h0);r;r&=r-1){
                    int h1=__builtin_ctz(r);
                    U valid=good[4]&tr(good[5],h0)&tr(good[6],h1)&tr(good[7],h0^h1);
                    for(;valid;valid&=valid-1){
                        int h[3]={h0,h1,__builtin_ctz(valid)};
                        hasTop=true;st[3]++;
                        memcpy(dp,base,sizeof(dp));
                        for(int i=0;i<3;i++){
                            int label=spread[P[6+i]]+2*spread[d[i]]+4*spread[h[i]];
                            for(int n:{1,2,cap[6+i]-3}){
                                int g=pos[n][label],dx=g&7,dy=g&56;
                                W mask=W((255<<dx)&255)*UINT64_C(0x0101010101010101);
                                const auto *from=srcword[g>>6];
                                for(int s=40;s>=n;s--)for(int w=0;w<512;w++){
                                    W x=dp[s-n][from[w]];
                                    x=((x<<dx)&mask)|((x>>(8-dx))&~mask);
                                    dp[s][w]|=(x<<dy)|(x>>((-dy)&63));
                                }
                            }
                        }
                        assert(((dp[8][0]|dp[40][0])&1)==0);
                        for(int n=1;n<=3;n++)for(int w=0;w<512;w++)
                            hit[n][w]=dp[8-n][w]|dp[40-n][w];
                        int remain[4]={},first[4]={};
                        for(int v=0;v<32768;v++)for(int n=1;n<=3;n++){
                            int u=negv[n][v];
                            if((hit[n][u>>6]>>(u&63))&1)break;
                            if(!remain[n]++)first[n]=v;
                        }
                        for(int n=1;n<=3;n++){
                            st[2*n+2]+=(remain[n]>0);st[2*n+3]+=remain[n];
                            maxleft[t][n]=max(maxleft[t][n],remain[n]);
                            if(remain[n] && !example[t][n]++){
                                int top=h[0]+32*h[1]+1024*h[2];
                                printf("EX %d %d %d %d %d %d\n",t,n,id,mid,top,first[n]);
                            }
                        }
                    }
                }
            }
            st[2]+=hasTop;
        }
    }
    assert(id==59);
    for(int t=0;t<2;t++){
        long long total[10]={};
        for(int o=0;o<6;o++){
            printf("ROW %d %d",o,t);
            for(int i=0;i<10;i++){printf(" %lld",stats[o][t][i]);total[i]+=stats[o][t][i];}
            puts("");
        }
        printf("TOTAL %d",t);for(auto n:total)printf(" %lld",n);puts("");
        printf("MAXHOLES %d %d %d %d\n",t,maxleft[t][1],maxleft[t][2],maxleft[t][3]);
        assert(total[1]==(t?86939:30331) && total[3]==(t?4302:3544));
    }
}
'''
with tempfile.TemporaryDirectory(prefix="packet_screen_") as tmp:
    path = Path(tmp)
    (path/"run.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","run.cpp","-o","run"],cwd=path,check=True)
    data = ''.join(' '.join(map(str,j))+'\n' for j in jobs)
    out = subprocess.check_output([str(path/"run")],input=data,text=True,timeout=265)
print("codes:",*codes)
print("templates: 0=one 4; 1=one 5 and one 6")
print("ROW orbit template: marked_orbits middle_survivors liftable_middles heavy_survivors "
      "(heavy_with_hole, heavy_light_pairs_without_sum) for <=1, <=2, <=3 copies")
print(out)

for line in out.splitlines():
    if not line.startswith("EX "):
        continue
    t,n,idx,mid,top,v = map(int,line.split()[1:])
    P,cap = jobs[idx][2:11],jobs[idx][11:]
    light = tuple((v>>(3*j))&7 for j in range(5))
    labs = [tuple(((P[6+i]>>j)&1)+2*((mid>>(5*i+j))&1)+4*((top>>(5*i+j))&1)
                  for j in range(5)) for i in range(3)]
    def indexed(L,nlight):
        result = 0
        for y in product(*(range(c+1) for c in cap[6:])):
            for z in range(nlight+1):
                u = tuple((-z*light[j]-sum(y[i]*labs[i][j] for i in range(3)))%8 for j in range(5))
                counts = (L-sum(y)-sum(u)-z,*u,*y)
                if all(0<=a<=c for a,c in zip(counts,cap)):
                    result += comb(nlight,z)*prod(comb(c,a) for c,a in zip(cap,counts))
        return result
    exact = [(indexed(8,r),indexed(40,r)) for r in range(4)]
    assert exact[n]==(0,0)
    print("verified example; template,through:",t,n,"capacities:",cap,"extras:",labs,
          "light:",light,"indexed packet (N8,N40) for 0..3 copies:",exact)
```
