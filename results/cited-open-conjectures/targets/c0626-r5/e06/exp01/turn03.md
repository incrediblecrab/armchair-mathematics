```python
from pathlib import Path
import subprocess

work = Path("/tmp/rank5_packet_23wuern7")
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <vector>
using namespace std;
using W = uint64_t;
using U = uint32_t;
struct Job {int o,a,b,p[9],c[9];};
static W base[41][512], dp[41][512], hit[4][512];
static int spread[32], pos[5][32768], negv[4][32768];
static uint16_t srcword[512][512];
static long long stats[6][2][7];
static int maxleft[2][4], examples[2][4];
int main(){
    vector<Job> jobs;
    ifstream jf("jobs"), pf("passes");
    assert(jf && pf);
    Job J;
    while(jf>>J.o>>J.a>>J.b){
        for(int &x:J.p)jf>>x;
        for(int &x:J.c)jf>>x;
        jobs.push_back(J);
    }
    assert(jobs.size()==60);
    for(int v=0;v<32;v++)for(int j=0;j<5;j++)
        spread[v]|=((v>>j)&1)<<(3*j);
    for(int v=0;v<32768;v++)for(int j=0;j<5;j++){
        int x=(v>>(3*j))&7;
        for(int r=1;r<=4;r++)pos[r][v]|=((r*x)&7)<<(3*j);
        for(int r=1;r<=3;r++)negv[r][v]|=((-r*x)&7)<<(3*j);
    }
    for(int a=0;a<512;a++)for(int w=0;w<512;w++)for(int j=0;j<3;j++)
        srcword[a][w]|=((((w>>(3*j))&7)-((a>>(3*j))&7))&7)<<(3*j);
    ofstream holes("light_holes.bin",ios::binary);
    int id,mid,last=-1,expected=0;
    while(pf>>id>>mid){
        J=jobs.at(id);
        U good[8]={};
        for(int i=1;i<8;i++)pf>>good[i];
        if(last!=id){
            memset(base,0,sizeof(base));
            for(int v=0;v<32768;v++){
                int s=0;
                bool ok=true;
                for(int j=0;j<5;j++){
                    int x=(v>>(3*j))&7;
                    s+=x;
                    if(x>J.c[j+1])ok=false;
                }
                if(ok)for(int z=0;z<=J.c[0] && z+s<=40;z++)
                    base[s+z][v>>6]|=W(1)<<(v&63);
            }
            last=id;
        }
        for(int top=0;top<32768;top++){
            int h[3]={top&31,(top>>5)&31,top>>10};
            int hx[8]={0,h[0],h[1],h[0]^h[1],h[2],h[0]^h[2],h[1]^h[2],h[0]^h[1]^h[2]};
            bool live=true;
            for(int m=1;m<8;m++)if(!((good[m]>>hx[m])&1)){live=false;break;}
            if(!live)continue;
            expected++;
            memcpy(dp,base,sizeof(dp));
            int labs[3];
            for(int i=0;i<3;i++){
                labs[i]=spread[J.p[6+i]]+2*spread[(mid>>(5*i))&31]+4*spread[h[i]];
                for(int r: {1,2,J.c[6+i]-3}){
                    int g=pos[r][labs[i]], dx=g&7, dy=(g&56);
                    W mask=W((255<<dx)&255)*UINT64_C(0x0101010101010101);
                    const auto *from=srcword[g>>6];
                    for(int s=40;s>=r;s--)for(int w=0;w<512;w++){
                        W x=dp[s-r][from[w]];
                        x=((x<<dx)&mask)|((x>>(8-dx))&~mask);
                        dp[s][w]|=(x<<dy)|(x>>((-dy)&63));
                    }
                }
            }
            assert(((dp[8][0]|dp[40][0])&1)==0);
            for(int r=1;r<=3;r++)for(int w=0;w<512;w++)
                hit[r][w]=dp[8-r][w]|dp[40-r][w];
            int remain[4]={},first[4]={-1,-1,-1,-1};
            array<W,512> missed{};
            for(int v=0;v<32768;v++){
                for(int r=1;r<=3;r++){
                    int u=negv[r][v];
                    if((hit[r][u>>6]>>(u&63))&1)break;
                    remain[r]++;
                    if(first[r]<0)first[r]=v;
                    if(r==3)missed[v>>6]|=W(1)<<(v&63);
                }
            }
            int t=(J.b>=0);
            auto &st=stats[J.o][t];
            st[0]++;
            for(int r=1;r<=3;r++){
                st[2*r-1]+=(remain[r]>0);
                st[2*r]+=remain[r];
                maxleft[t][r]=max(maxleft[t][r],remain[r]);
                if(remain[r] && r>=2 && examples[t][r]++==0)
                    printf("first surviving through %d copies, template %d: job %d mid %d top %d light %d; heavy extras %d %d %d; remaining %d\n",
                           r,t,id,mid,top,first[r],labs[0],labs[1],labs[2],remain[r]);
            }
            if(remain[3]){
                U key[3]={U(id),U(mid),U(top)};
                holes.write(reinterpret_cast<const char*>(key),sizeof(key));
                holes.write(reinterpret_cast<const char*>(missed.data()),sizeof(missed));
            }
        }
    }
    assert(expected==7846);
    puts("orbit template heavy_lifts | heavy_with_hole,heavy_light_pairs_without_sum after <=1, <=2, <=3 copies");
    for(int t=0;t<2;t++){
        long long total[7]={};
        for(int o=0;o<6;o++){
            printf("%d %s",o,t?"5,6":"4");
            for(int i=0;i<7;i++){
                printf(" %lld",stats[o][t][i]);
                total[i]+=stats[o][t][i];
            }
            puts("");
        }
        printf("TOTAL %s",t?"5,6":"4");
        for(auto n:total)printf(" %lld",n);
        printf("; max holes per heavy: %d %d %d\n",maxleft[t][1],maxleft[t][2],maxleft[t][3]);
    }
}
'''
(work/"light.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","light.cpp","-o","light"],cwd=work,check=True)
out = subprocess.check_output([str(work/"light")],cwd=work,text=True,timeout=255)
(work/"light_stats").write_text(out)
print(out)
```
