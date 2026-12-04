```python
from pathlib import Path
import tempfile, subprocess

data = """768 710070 700071 770001 010077
768 710070 700071 710061 070017
768 710070 700071 710007 070071
768 710070 700071 170007 610071
544 710070 701070 700170 700035
544 710070 701070 700170 340035
544 710070 701070 700170 304035
544 710070 701070 700170 744035
544 710070 701070 700170 300435
544 710070 701070 700170 740435
544 710070 701070 700170 704435
544 710070 701070 700170 344435
544 710070 701070 700170 300075
544 710070 701070 700170 700071
544 710070 701070 700170 740075
544 710070 701070 700170 704075
544 710070 701070 700170 344075
544 710070 701070 700170 700475
544 710070 701070 700170 340475
544 710070 701070 700170 304475
544 710070 701070 700170 744475
768 071007 070107 170007 070017
"""
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
using namespace std;
constexpr int Q=7*0x111111;
int C[4],m,cap[10],loss,la,lb,id,mask;
vector<int> lights;
struct E{int s,l;};
vector<E> nonbasis;
signed char weight[1<<23];
unsigned char memo[7][32768]; // indexed by the first five coordinates; sum is fixed
long long hist[4][4][4], examples;
int digs(int a){int r=0;for(int j=0;j<6;j++)r|=((a>>(3*j))&7)<<(4*j);return r;}
int index5(int s){return (s&7)|((s>>1)&56)|((s>>2)&448)|((s>>3)&3584)|((s>>4)&28672);}
int plus8(int a,int b){return (a+b)&Q;}
int mul(int a,int k){int t=0;while(k--)t=plus8(t,a);return t;}
void coeff(int d,int s,int l){
    if(d==4){nonbasis.push_back({s,l});return;}
    for(int k=0;k<=cap[d+6];k++){
        coeff(d+1,s,l+k);s=plus8(s,C[d]);
    }
}
bool avoids(int k,int c){
    auto &v=memo[k][index5(c)];
    if(v)return v==1;
    for(auto [s,l]:nonbasis){
        int w=weight[plus8(s,c)];
        if(w>=0&&(w+l+k==8||w+l+k==40)){v=2;return false;}
    }
    v=1;return true;
}
void prep(){
    for(int i=0;i<10;i++)cap[i]=7-2*((m>>i)&1)-((mask>>i)&1);
    for(int a=0;a<262144;a++){
        int c=digs(a),w=0;bool ok=true;
        for(int j=0;j<6;j++){int v=(a>>(3*j))&7;w+=v;ok&=v<=cap[j];}
        weight[c]=ok?w:-1;
    }
    nonbasis.clear();coeff(0,0,0);memset(memo,0,sizeof(memo));
}
void box(){
    int A=3-la,B=3-lb;
    auto& h=hist[la][lb];
    ++h[0];
    vector<int> va,vb;
    for(int c:lights){
        // Try two copies first: the cheap scale-16 restriction greatly prunes the lifts.
        bool t2=A<2||avoids(2,mul(c,2));
        bool t1=(A==0)||((t2||B<=1)&&avoids(1,c));
        bool t3=(A<3)||((t1&&t2)&&avoids(3,mul(c,3)));
        if(t1&&t2&&t3)va.push_back(c);
        if(B==0||(t1&&(B<2||t2)&&(B<3||t3)))vb.push_back(c);
    }
    if(va.empty()||vb.empty())return;
    ++h[1];
    long long pairs=0;int u=0,v=0;
    if(B==0){
        pairs=(long long)va.size()*vb.size();u=va[0];v=vb[0];
    }else{
        for(auto a:va)for(auto b:vb){
            bool ok=true;int s=0;
            for(int i=1;i<=A&&ok;i++){
                s=plus8(s,a);int t=s;
                for(int j=1;j<=B&&ok;j++){t=plus8(t,b);ok=avoids(i+j,t);}
            }
            if(ok){u=a;v=b;++pairs;}
        }
    }
    if(pairs){
        ++h[2];h[3]+=pairs;
        if(examples++<65){
            printf("joint id=%d lossMask=%d lightLoss=%d,%d pairs=%lld example=",id,mask,la,lb,pairs);
            for(auto c:{u,v}){for(int j=0;j<6;j++)putchar('0'+((c>>(4*j))&7));putchar(' ');}
            puts("");
        }
    }
}
int main(){
    for(int a=0;a<262144;a++){
        int w=0;for(int j=0;j<6;j++)w+=(a>>(3*j))&7;
        if(w%8==7)lights.push_back(digs(a));
    }
    char s[4][8];int tested=0;
    while(scanf("%d%7s%7s%7s%7s",&m,s[0],s[1],s[2],s[3])==5){
        for(int j=0;j<4;j++){C[j]=0;for(int k=0;k<6;k++)C[j]|=(s[j][k]-'0')<<(4*k);}
        // If a heavy witness fits, it also fits any choice of lights.
        // Obtain the tight-heavy masks once at ceilings, avoiding 176 table rebuilds.
        mask=0;prep();vector<int> tight;
        for(auto e:nonbasis){(void)e;}
        for(int a=0;a<=cap[6];a++)for(int b=0;b<=cap[7];b++)
        for(int c=0;c<=cap[8];c++)for(int d=0;d<=cap[9];d++){
            int t=plus8(plus8(mul(C[0],a),mul(C[1],b)),plus8(mul(C[2],c),mul(C[3],d)));
            int w=weight[t],l=a+b+c+d+w;
            if(w<0||(l!=8&&l!=40))continue;
            int hit=0;for(int j=0;j<6;j++)hit|=(((t>>(4*j))&7)==cap[j])<<j;
            int v[]={a,b,c,d};for(int j=0;j<4;j++)hit|=(v[j]==cap[j+6])<<(j+6);
            tight.push_back(hit);
        }
        for(mask=0;mask<1024;mask++){
            int n=__builtin_popcount(mask);if(n>3)continue;
            bool ok=true;for(int t:tight)if(!(mask&t)){ok=false;break;}if(!ok)continue;
            prep();if(!avoids(0,0))abort();
            for(la=0;la<=3;la++)for(lb=la;lb<=3;lb++)if(n+la+lb==3){++tested;box();}
        }
        ++id;
    }
    printf("minimal boxes up to exchanging lights, summed over heavy survivors: %d\n",tested);
    for(int a=0;a<=3;a++)for(int b=a;b<=3;b++){
        auto &h=hist[a][b];if(h[0])printf("lossLights %d,%d heavyCases %lld individuallyViable %lld jointlyViable %lld orderedAssignments %lld\n",a,b,h[0],h[1],h[2],h[3]);
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    w=Path(d); (w/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","s"],cwd=w,check=True)
    subprocess.run(["./s"],input=data,text=True,cwd=w,check=True,timeout=275)
```
