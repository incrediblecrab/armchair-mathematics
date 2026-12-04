```python
from pathlib import Path
import tempfile, subprocess

# Exhaust the next entire support size, across both B regions. In a
# nonpositive normalized direction, turn 17 lets us mark EVERY size-7
# row as mixed mod 2. Short-circuit only on rigorous exclusion tests.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using I=long long;
using W=unsigned long long;
using A=array<int,7>;
using V=array<int,5>;
using DP=array<array<I,18>,19>;
constexpr unsigned ALL=(1u<<18)-1,HIGH=0x8888888;
constexpr int ds[]={2,3,6,9,18},units[]={1,5,7,11,13,17},p3[]={1,3,9,27,81,243,729};
int ker[18],opt[8]; I ch[8][8];
V f[8][5][8],sub3[8][8];
int pc(unsigned m){return __builtin_popcount(m);}
unsigned rot(unsigned m,int y){return ((m<<y)&ALL)|(m>>(18-y));}
using Bits=array<W,35>;
Bits nz[2187],whole;
void tables(){
    for(auto &a:f)for(auto &b:a)for(auto &v:b)v.fill(20);
    for(auto &a:sub3)for(auto &v:a)v.fill(20);
    for(unsigned m=1;m<=ALL;++m){
        int n=pc(m);if(n>7)continue;
        int z=__builtin_ctz(m),s=0;
        for(int x=0;x<18;++x)if(m>>x&1){
            if((x-z)%2)s|=1;if((x-z)%3)s|=2;
        }
        opt[n]|=1<<s;
        unsigned d[8]={1};int p=0;
        for(int x=0;x<18;++x)if(m>>x&1)
            for(int k=++p;k;--k)d[k]|=rot(d[k-1],x);
        for(int k=0;k<=n;++k)for(int j=0;j<5;++j){
            unsigned w=0;
            for(unsigned a=d[k];a;a>>=ds[j])w|=a&((1u<<ds[j])-1);
            int b=pc(w)-1;
            f[n][s][k][j]=min(f[n][s][k][j],b);
            f[n][4][k][j]=min(f[n][4][k][j],b);
            if(!(s&2) && j<3){
                int w=0;for(int a=0;a<18;++a)if(d[k]>>a&1)
                    w|=1<<(((a+180-k*(z%3))%18)/3%ds[j]);
                sub3[n][k][j]=min(sub3[n][k][j],pc(w)-1);
            }
        }
    }
    for(int n=0;n<8;++n){
        ch[n][0]=ch[n][n]=1;for(int k=1;k<n;++k)ch[n][k]=ch[n-1][k-1]+ch[n-1][k];
    }
    for(int z=0;z<18;++z)ker[z]=(3*(z%2==0)-1)*(36*(z%9==0)-8*(z%3==0)-1);
    for(int t=0;t<2187;++t){
        whole[t/64]|=1ULL<<(t%64);
        for(int j=0;j<2187;++j){
            int z=0;for(int i=0;i<7;++i)z+=(t/p3[i]%3)*(j/p3[i]%3);
            if(z%3)nz[j][t/64]|=1ULL<<(t%64);
        }
    }
}
A y,c,typ,seq;vector<A>stab;
struct Occ{array<unsigned char,7> k;unsigned code;int priority;};
vector<Occ> all,valid;
void gen(int i,int rem,int sum,Occ o){
    if(i==7){if(!rem && sum%18==0)all.push_back(o);return;}
    for(int k=max(0,rem-7*(6-i));k<=min(rem,7);++k){
        Occ v=o;v.k[i]=k;v.code|=k<<(4*i);v.priority+=(k-3)*(k-3);
        gen(i+1,rem-k,sum+k*y[i],v);
    }
}
struct GF2{
    unsigned piv[14]{};
    bool add(unsigned z){
        while(z&16383){
            int i=__builtin_ctz(z);
            if(!piv[i]){piv[i]=z;return true;}z^=piv[i];
        }
        return !z;
    }
};
I patterns,nodes,stats[8][6]{};
bool test(const vector<Occ>&oc,unsigned &mono,bool complete){
    ++nodes;unsigned mixed=0,m3=0;
    GF2 eq;Bits ok=whole;
    auto fix=[&](int i){return eq.add((1u<<(7+i))^((c[i]&1)?1u<<i:0));};
    for(int i=0;i<7;++i){
        if(typ[i]!=4){
            if(typ[i]&1)mixed|=1u<<i;else mono|=1u<<i;
            if(!(typ[i]&2))m3|=1u<<i;
        }
    }
    if(mono&mixed)return false;
    for(unsigned v=mono;v;v&=v-1)if(!fix(__builtin_ctz(v)))return false;
    unsigned old;
    do{
        old=mono;
        for(auto &o:oc){
            V b{},w{};int proj=0,form=0;unsigned partial=0,pform=0;
            for(int i=0;i<7;++i){
                int k=o.k[i];if(!k)continue;
                if(k==c[i]){pform|=1u<<(7+i);continue;}
                partial|=1u<<i;if(k&1)pform|=1u<<i;
                auto &v=f[c[i]][typ[i]][k];
                for(int j=0;j<5;++j)b[j]+=v[j];
                if(m3>>i&1){
                    for(int j=0;j<3;++j)w[j]+=sub3[c[i]][k][j];
                }else proj+=v[1];
            }
            if(b[1]>=2 && b[3]>=8 &&
               (!(partial&~mono) || (b[2]>=5 && b[4]>=17))){
                if(partial&mixed)return false;
                for(unsigned v=partial&~mono;v;v&=v-1)if(!fix(__builtin_ctz(v)))return false;
                mono|=partial;if(!eq.add(pform|16384))return false;
            }
            bool fibre=w[0]>=1 && w[1]>=2 && w[2]>=5;
            bool only3=b[0]>=1 && b[2]>=5 && b[3]>=8 && b[4]>=17;
            if((fibre && proj>=2) || (only3 && b[1]>=2))return false;
            if(complete && !(partial&~m3) && (fibre || only3)){
                for(int i=0;i<7;++i)
                    form+=p3[i]*((m3>>i&1)?o.k[i]%3:int(o.k[i]==c[i]));
                bool any=false;for(int j=0;j<35;++j)any|=(ok[j]&=nz[form][j])!=0;
                if(!any)return false;
            }
        }
    }while(mono!=old);
    return true;
}
void branch(int depth,unsigned mono){
    while(depth<7 && typ[seq[depth]]!=4)++depth;
    if(!test(valid,mono,depth==7))return;
    if(depth==7){++patterns;return;}
    int i=seq[depth];
    for(int s=0;s<4;++s)if((opt[c[i]]>>s&1) && (!(mono>>i&1) || !(s&1))){
        typ[i]=s;branch(depth+1,mono);
    }
    typ[i]=4;
}
void screen(I S,int m){
    unsigned code=HIGH,mono=0;
    for(int i=0;i<7;++i){
        code+=c[i]<<(4*i);seq[i]=i;
        typ[i]=c[i]==7?3:c[i]==1?0:4;
        if(c[i]==1)mono|=1u<<i;
    }
    stable_sort(seq.begin(),seq.end(),[](int a,int b){return c[a]>c[b];});
    valid.clear();size_t j=0;
    for(;j<all.size() && valid.size()<48;++j)
        if(((code-all[j].code)&HIGH)==HIGH)valid.push_back(all[j]);
    if(!test(valid,mono,false))return;
    for(;j<all.size();++j)if(((code-all[j].code)&HIGH)==HIGH)valid.push_back(all[j]);
    if(!test(valid,mono,false))return;
    ++stats[m][3];I before=patterns;
    branch(0,mono);
    if(before<patterns){
        ++stats[m][4];stats[m][5]+=patterns-before;
        if(stats[m][4]<=8){
            printf("residual max=%d S=%lld patterns=%lld",m,S,patterns-before);
            for(int i=0;i<7;++i)printf(" %d:%d",y[i],c[i]);puts("");
        }
    }
}
void counts(int i,int rem,const DP &pre){
    if(i<6){
        DP d=pre;
        for(int a=1;a<=min(7,rem-(6-i));++a){
            for(int k=min(18,37-rem+a);k;--k){
                int t=y[i];
                for(int z=0;z<t;++z)d[k][z]+=d[k-1][z+18-t];
                for(int z=t;z<18;++z)d[k][z]+=d[k-1][z-t];
            }
            if(rem-a<=7*(6-i)){c[i]=a;counts(i+1,rem-a,d);}
        }
        return;
    }
    c[6]=rem;assert(rem>=1 && rem<=7);
    for(auto &p:stab){
        int cmp=0;for(int j=0;j<7;++j)if((cmp=c[j]-c[p[j]]))break;
        if(cmp>0)return;
    }
    int m=*max_element(c.begin(),c.end());++stats[m][0];
    I S=0;
    for(int a=0;a<=rem;++a){
        I x=0;for(int z=0;z<18;++z)x+=pre[18-a][z]*ker[(z+a*y[6])%18];
        S+=x*ch[rem][a];
    }
    if(S>0)return;
    ++stats[m][S==0?2:1];screen(S,m);
}
int main(){
    tables();DP d{};d[0][0]=1;vector<bool>seen(1<<18);I labeled=0;
    for(unsigned m=1;m<=ALL;++m){
        if(seen[m] || pc(m)!=7)continue;
        int ix[18]{},n=0;for(int t=0;t<18;++t)if(m>>t&1){ix[t]=n;y[n++]=t;}
        stab.clear();
        for(int u:units)for(int b=0;b<18;++b){
            unsigned q=0;A p{};
            for(int i=0;i<7;++i){int t=(u*y[i]+b)%18;q|=1u<<t;p[i]=ix[t];}
            seen[q]=true;if(q==m)stab.push_back(p);
        }
        labeled+=108/stab.size();all.clear();gen(0,18,0,{});
        stable_sort(all.begin(),all.end(),[](const Occ&a,const Occ&b){return a.priority<b.priority;});
        counts(0,37,d);
    }
    assert(labeled==31824);
    for(int m:{6,7})
        printf("support=7 max=%d: affine orbits=%lld S<0=%lld S=0=%lld "
               "after root constraints=%lld after joint row types/residues=%lld type patterns=%lld\n",
               m,stats[m][0],stats[m][1],stats[m][2],stats[m][3],stats[m][4],stats[m][5]);
    printf("feasibility calls=%lld\n",nodes);
}
'''
with tempfile.TemporaryDirectory() as td:
    exe = Path(td)/"seven"
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    subprocess.run([str(exe)],check=True)
```
