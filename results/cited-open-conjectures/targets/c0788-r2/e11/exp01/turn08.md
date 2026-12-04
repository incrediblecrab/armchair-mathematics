```python
from pathlib import Path
import tempfile, subprocess

old = Path("/tmp/harborth18-oeywlzib/low.bin")
td = Path(tempfile.mkdtemp(prefix="harborth18-parity-"))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using I=long long;
using W=unsigned long long;
using H=array<int,18>;
using V=array<int,5>;
constexpr I T=17672631900LL;
constexpr unsigned ALL=(1u<<18)-1;
constexpr W RHS=1ULL<<40;
const int ds[]={2,3,6,9,18},units[]={1,5,7,11,13,17};
unsigned rot(unsigned m,int y){return ((m<<y)&ALL)|(m>>(18-y));}
V f[3][9][9]; // 0 unrestricted; 1 monochromatic mod 2; 2 mixed
int ev[9][5][2];
void tables(){
    for(auto &a:f)for(auto &b:a)for(auto &v:b)v.fill(19);
    for(auto &a:ev)for(auto &b:a)b[0]=b[1]=19;
    for(unsigned m=0;m<=ALL;++m){
        int c=__builtin_popcount(m);if(c>8)continue;
        int e=__builtin_popcount(m&(ALL/3)),s=(e && e<c)?2:1;
        unsigned d[9]={1};int p=0;
        for(int y=0;y<18;++y)if(m>>y&1)
            for(int k=++p;k>0;--k)d[k]|=rot(d[k-1],y);
        for(int k=0;k<=c;++k)for(int j=0;j<5;++j){
            unsigned w=0;
            for(unsigned z=d[k];z;z>>=ds[j])w|=z&((1u<<ds[j])-1);
            int b=__builtin_popcount(w)-1;
            f[0][c][k][j]=min(f[0][c][k][j],b);
            f[s][c][k][j]=min(f[s][c][k][j],b);
        }
        for(int k=0;k<=c/2;++k){
            unsigned a=0,b=0;
            for(int j=0;j<9;++j)if(d[2*k]>>(2*j)&1){a|=1u<<(j%3);b|=1u<<j;}
            ev[c][k][0]=min(ev[c][k][0],__builtin_popcount(a)-1);
            ev[c][k][1]=min(ev[c][k][1],__builtin_popcount(b)-1);
        }
    }
}
H h{};
vector<int> ys;
void sortrows(){
    ys.clear();for(int y=0;y<18;++y)if(h[y])ys.push_back(y);
    stable_sort(ys.begin(),ys.end(),[](int a,int b){return h[a]>h[b];});
}
struct System{
    W piv[36]{};
    bool add(W x){
        for(W z=x&~RHS;z;z=x&~RHS){
            int i=__builtin_ctzll(z);
            if(!piv[i]){piv[i]=x;return true;}x^=piv[i];
        }
        return !x;
    }
};
struct Occ{
    W eq;unsigned partial;
    array<unsigned char,18> k;
    V base;
};
vector<Occ> occ;
int suffix[19];
unsigned reach[19][19];
void enumerate(int i,int rem,int target,Occ o){
    if(!(reach[i][rem]>>target&1))return;
    if(!rem){occ.push_back(o);return;}
    int y=ys[i],c=h[y];
    for(int k=max(0,rem-suffix[i+1]);k<=min(rem,c);++k){
        Occ v=o;v.k[i]=k;
        if(k==c)v.eq^=1ULL<<(i+18);
        else if(k){v.partial|=1u<<i;if(k&1)v.eq^=1ULL<<i;}
        for(int j=0;j<5;++j)v.base[j]+=f[0][c][k][j];
        enumerate(i+1,rem-k,(target+18*9-y*k)%18,v);
    }
}
I visited=0;
bool possible(unsigned mono,unsigned mixed,bool branch){
    ++visited;
    System sys;
    auto fix=[&](int i){
        return sys.add((1ULL<<(18+i))^((h[ys[i]]&1)?1ULL<<i:0));
    };
    for(unsigned z=mono;z;z&=z-1)if(!fix(__builtin_ctz(z)))return false;
    bool changed;
    do{
        changed=false;
        for(const auto &o:occ){
            V b=o.base;
            for(unsigned z=(mono|mixed)&o.partial;z;z&=z-1){
                int i=__builtin_ctz(z),c=h[ys[i]],k=o.k[i];
                auto &v=f[(mixed>>i&1)?2:1][c][k];
                for(int j=1;j<5;++j)b[j]+=v[j]-f[0][c][k][j];
            }
            // If all partial rows have fixed parity, the attainable
            // sums lie in one parity class. C9 is then the only factor
            // left, via the isomorphism 2C18 -> C9 (reduction mod 9).
            bool fixed=(o.partial&~mono)==0;
            if(b[1]<2 || b[3]<8 || (!fixed && (b[2]<5 || b[4]<17)))continue;
            // Otherwise Kneser rules out stabilizer indices 3,6,9,18.
            // Avoidance requires the ENTIRE sumset to be the odd coset.
            if(o.partial&mixed)return false;
            for(unsigned z=o.partial&~mono;z;z&=z-1){
                if(!fix(__builtin_ctz(z)))return false;
                changed=true;
            }
            mono|=o.partial;
            if(!sys.add(o.eq|RHS))return false;
        }
    }while(changed);
    if(branch){
        unsigned free=((1u<<ys.size())-1)&~(mixed|mono);
        if(free){
            unsigned bit=free&-free;
            return possible(mono|bit,mixed,true) || possible(mono,mixed|bit,true);
        }
    }
    return true;
}
FILE *out;
I readn=0,initial=0,left=0,nocc=0;
map<pair<int,int>,I> hist;
void process(){
    ++readn;sortrows();
    int r=ys.size();suffix[r]=0;
    for(int k=0;k<=18;++k)reach[r][k]=(k==0);
    for(int i=r-1;i>=0;--i){
        int y=ys[i],c=h[y];suffix[i]=suffix[i+1]+c;
        for(int k=0;k<=18;++k){
            unsigned w=0;
            for(int a=0;a<=min(k,c);++a)w|=rot(reach[i+1][k-a],(a*y)%18);
            reach[i][k]=w;
        }
    }
    occ.clear();enumerate(0,18,0,{});nocc+=occ.size();
    unsigned mono=0;
    for(int i=0;i<r;++i)if(h[ys[i]]==1)mono|=1u<<i;
    if(!possible(mono,0,false))return;
    ++initial;
    if(!possible(mono,0,true))return;
    ++left;++hist[{h[ys[0]],r}];
    unsigned char buf[18];for(int y=0;y<18;++y)buf[y]=h[y];
    assert(fwrite(buf,1,18,out)==18);
}

// Regenerate the incoming slice if the sandbox does not preserve /tmp.
using B6=array<int,6>;
B6 base{};
I C[38][38];
vector<array<int,3>> lifts[25];
vector<H> perms;
I score(){
    I d[19][18]{};d[0][0]=1;int p=0;
    for(int y=0;y<18;++y)for(int a=0;a<h[y];++a)
        for(int k=min(++p,18);k>0;--k)for(int s=0;s<18;++s)
            d[k][s]+=d[k-1][(18+s-y)%18];
    I S=0;for(int s=0;s<18;++s)
        S+=d[18][s]*(3*(s%2==0)-1)*(36*(s%9==0)-8*(s%3==0)-1);
    return S;
}
bool even(int i,int rem,int z,int a,int b){
    if(!rem)return z%9==0 && a>=2 && b>=8;
    if(i==(int)ys.size() || h[ys[i]]<3)return false;
    int y=ys[i],c=h[y];
    for(int k=min(c/2,rem);k>=0;--k)
        if(ev[c][k][0]>=0 && even(i+1,rem-k,z+k*y,a+ev[c][k][0],b+ev[c][k][1]))return true;
    return false;
}
void lift(int i){
    if(i<6){
        for(auto q:lifts[base[i]]){
            for(int j=0;j<3;++j)h[i+6*j]=q[j];
            lift(i+1);
        }return;
    }
    for(const H &p:perms){
        int cmp=0;for(int y=0;y<18;++y)if((cmp=h[y]-h[p[y]]))break;
        if(cmp>0)return;
    }
    sortrows();if(even(0,9,0,0,0) || score()>0)return;
    process();
}
void bases(int i,int left){
    if(i<6){
        for(int a=max(0,left-(5-i)*24);a<=min(24,left);++a){
            base[i]=a;bases(i+1,left-a);
        }return;
    }
    if(left)return;
    for(int u:{1,5})for(int b=0;b<6;++b){
        B6 q{};for(int y=0;y<6;++y)q[y]=base[(u*y+b)%6];
        if(q<base)return;
    }
    I d[19][6]{};d[0][0]=1;int p=0;
    for(int y=0;y<6;++y)for(int a=0;a<base[y];++a)
        for(int k=min(++p,18);k>0;--k)for(int s=0;s<6;++s)
            d[k][s]+=d[k-1][(s+6-y)%6];
    int r6[]={2,1,-1,-2,-1,1};I B=T;
    for(int z=0;z<6;++z)B+=d[18][z]*(3*(z%2?-1:1)+4*(z%3?-1:2)+12*r6[z]);
    if(B>0)return;
    perms.clear();
    for(int u:units)for(int b=0;b<18;++b){
        H p{};bool ok=true;
        for(int y=0;y<18;++y){p[y]=(u*y+b)%18;ok&=base[y%6]==base[p[y]%6];}
        if(ok)perms.push_back(p);
    }
    lift(0);
}
int main(int argc,char**argv){
    tables();
    out=fopen(argv[2],"wb");assert(out);
    if(FILE *in=fopen(argv[1],"rb")){
        unsigned char buf[19];size_t n;
        while((n=fread(buf,1,19,in))){
            assert(n==19 && buf[0]==0);
            for(int y=0;y<18;++y)h[y]=buf[y+1];
            assert(accumulate(h.begin(),h.end(),0)==37);process();
        }
        assert(!ferror(in));fclose(in);
    }else{
        puts("Regenerating B<=0 orbits from scratch.");fflush(stdout);
        for(int a=0;a<=8;++a)for(int b=0;b<=8;++b)for(int c=0;c<=8;++c)
            lifts[a+b+c].push_back({a,b,c});
        bases(0,37);
    }
    assert(readn==21602 && fclose(out)==0);
    printf("Low-B parity closure: input=%lld height-cancelling occupancies=%lld "
           "remain before mixed/mono branching=%lld after branching=%lld search calls=%lld\n",
           readn,nocc,initial,left,visited);
    for(auto p:hist)printf("  (max height count=%d, support=%d): %lld\n",
                           p.first.first,p.first.second,p.second);
}
'''
exe = td/"parity"
subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
               input=src,text=True,check=True)
subprocess.run([str(exe), str(old), str(td/"remaining.bin")], check=True)
print("Checkpoint, 18 unsigned height counts per record:",td/"remaining.bin")
```
