```python
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import shutil
import subprocess

# Each record represents an entire orbit of directed profiles. Regenerate
# the records in turn-6 order if that run's temporary file did not persist.
source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using H=unsigned __int128;
using F=array<unsigned char,16>;
struct Pair {int m,p,w; F x,y;};
vector<Pair> records;
int D[]={1,2,3,1,2,3,0,1,2,3,4,5,6};
int arc[13][2][7][2],loc[16][16][2],gen[4][13][4];
int dig(int p,int r){return (p>>(2*r))&3;}
int sh(int a,int t){return a>=14?a:7*(a/7)+(a%7+t+7)%7;}
int low(H x){return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
int pop(H x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
void setup(int m){
    for(int r=0;r<13;r++)for(int h=0;h<2;h++)for(int i=0;i<7;i++){
        int a=7*(3<=r&&r<6)+i,b=7*(r>=3)+(i+D[r])%7;
        if(h)swap(a,b);
        arc[r][h][i][0]=a;arc[r][h][i][1]=b;loc[a][b][0]=r;loc[a][b][1]=h;
    }
    for(int g=0;g<4;g++)for(int r=0;r<13;r++){
        auto v=[g](int a){int l=a/7;return 7*(l^(g==2))+((g==0?3:1)*(a%7)+(g==1?l:0))%7;};
        int a=v(arc[r][0][0][0]),b=v(arc[r][0][0][1]); if(g==3)swap(a,b);
        int s=loc[a][b][0],h=loc[a][b][1];
        for(int d=0;d<4;d++){
            int e=h?((d&1)*2+d/2):d;
            if((g==2)^(g==3&&!m))e^=3;
            gen[g][r][d]=e<<(2*s);
        }
    }
}
struct Seed{F f{};array<unsigned char,13> phase{};};
struct Row{int r,i,a,b;U mask;H ban;};
struct Seeds{
    H col[39]{};vector<Row> rows;vector<Seed> out;int seen[13],p;Seed cur;
    void rec(H av,U mis,int gaps){
        if(!mis){assert(gaps==14);out.push_back(cur);return;}
        H best=0;int sz=1000;
        for(U t=mis;t;t&=t-1){H z=av&col[__builtin_ctzll(t)];int n=pop(z);
            if(n<sz){best=z;sz=n;if(n<=1)break;}}
        while(best){
            int j=low(best);best&=best-1;auto &e=rows[j];int old=seen[e.r],g=gaps;
            if(dig(p,e.r)==3&&old>=0){
                int d=abs(old-e.i);d=min(d,7-d);
                if(!d||(g&(1<<d)))continue;
                g|=1<<d;
            }
            seen[e.r]=e.i;cur.phase[e.r]=e.i;cur.f[e.a]=e.b;
            rec(av&~e.ban,mis&~e.mask,g);seen[e.r]=old;
        }
    }
    Seeds(int profile,int m,int side):p(profile^(side?((1<<26)-1):0)){
        fill(seen,seen+13,-1);int phase=0;
        for(int r=0;r<13;r++)for(int h=0;h<2;h++)if(dig(p,r)&(1<<h))phase-=(1-2*h)*D[r];
        int from=7*side,to=7*(side^(!m))+(phase%7+7)%7;
        cur.f[14]=15;cur.f[from]=14;cur.f[15]=to;int s=0;
        for(int r=0;r<13;r++)for(int h=0;h<2;h++)if(dig(p,r)&(1<<h)){
            for(int i=0;i<7;i++){
                int a=arc[r][h][i][0],b=arc[r][h][i][1];if(a==from||b==to)continue;
                int t=13+a-(a>from),v=26+b-(b>to);H bit=H(1)<<rows.size();
                col[s]|=bit;col[t]|=bit;col[v]|=bit;
                rows.push_back({r,i,a,b,(U(1)<<s)|(U(1)<<t)|(U(1)<<v),0});
            }s++;
        }
        for(auto &e:rows)for(U t=e.mask;t;t&=t-1)e.ban|=col[__builtin_ctzll(t)];
        rec((H(1)<<rows.size())-1,(U(1)<<39)-1,0);
    }
};
map<int,int> classes;unordered_set<int> used;
void prof(int m,int r,int p,int z,int t,int layer,int flow){
    if(z>3||t>3||z+13-r<3||t+13-r<3)return;
    if(r==13){
        if(layer!=-m||flow!=m-1||!used.insert(p).second)return;
        vector<int> q{p};
        for(size_t j=0;j<q.size();j++)for(int g=0;g<4;g++){
            int a=0;for(int s=0;s<13;s++)a|=gen[g][s][dig(q[j],s)];
            if(used.insert(a).second)q.push_back(a);
        }
        classes[*min_element(q.begin(),q.end())]=q.size();return;
    }
    int w=r<3?1:r<6?-1:0;
    for(int d=0;d<4;d++)prof(m,r+1,p|(d<<(2*r)),z+(d==0),t+(d==3),
        layer+w*((d==3)-(d==0)),flow+(r>=6)*((d==1)-(d==2)));
}
void regenerate(){
    for(int m:{1,0}){
        setup(m);classes.clear();used.clear();prof(m,0,0,0,0,0,0);
        for(auto [p,w]:classes){
            Seeds X(p,m,0),Y(p,m,1);vector<int>s;
            for(int r=0;r<13;r++)if(dig(p,r)==1||dig(p,r)==2)s.push_back(r);
            for(auto &x:X.out)for(auto &y:Y.out){
                int dif=0;for(int r:s){
                    int b=1<<((x.phase[r]+7-y.phase[r])%7);if(dif&b)break;dif|=b;
                }
                if(dif==127)records.push_back({m,p,w,x.f,y.f});
            }
        }
    }
}
void readrecords(const char* path){
    if(*path=='-'){regenerate();return;}
    ifstream in(path,ios::binary);unsigned char b[38];
    while(in.read((char*)b,38)){
        Pair t{};t.m=b[0];t.p=b[1]+256*b[2]+65536*b[3]+16777216*b[4];t.w=b[5];
        copy(b+6,b+22,t.x.begin());copy(b+22,b+38,t.y.begin());records.push_back(t);
    }
}
F trans(const F& f,int t){
    F g;for(int i=0;i<16;i++)g[sh(i,t)]=sh(f[i],t);return g;
}
F inv(const F& f){F g;for(int i=0;i<16;i++)g[f[i]]=i;return g;}
int agree(const F& f,const F& g){int n=0;for(int i=0;i<16;i++)n+=f[i]==g[i];return n;}

struct Domain{uint16_t d[64];};
static unsigned char gaps[7][128],orb[256],ph[256];
void gapsetup(){
    for(int i=0;i<7;i++)for(int S=0;S<128;S++){
        int g=0;
        for(int j=0;j<7;j++)if(S&(1<<j)){
            int a=abs(i-j);a=min(a,7-a);
            if(!a||(g&(1<<(a-1)))){g=128;break;}
            g|=1<<(a-1);
        }gaps[i][S]=g;
    }
    fill(orb,orb+256,255);
    int n=0;
    for(int a=0;a<16;a++)for(int b=a+1;b<16;b++){
        if(a==14&&b==15)continue;
        if(orb[16*a+b]!=255)continue;
        for(int t=0;t<7;t++){
            int i=sh(a,t),j=sh(b,t);orb[16*i+j]=n;orb[16*j+i]=n+1;
            ph[16*i+j]=ph[16*j+i]=t;
        }n+=2;
    }assert(n==34);
}
struct Extension{
    F old[28],f{},witness{};
    Domain initial{},keep[256]{};
    unsigned char edge[60][16]{},bucket[34]{};
    U cover[256]{};
    uint64_t nodes=0,leaves=0;
    Extension(const Pair& xy){
        int n=0;for(F h:{xy.x,xy.y})for(int t=0;t<7;t++){
            old[n++]=trans(h,t);old[n]=inv(old[n-1]);n++;
        }
        for(int a=0;a<16;a++)for(int b=0;b<16;b++)if(a!=b&&(a<14||b<14)){
            int p=16*a+b;
            auto add=[&](int c,int i){
                initial.d[c]|=1u<<i;edge[c][i]=p;cover[p]|=U(1)<<c;
            };
            add(a,b);add(16+b,a);
            for(int k=0;k<28;k++)if(old[k][a]==b)add(32+k,a);
        }
        for(int p=0;p<256;p++)if(cover[p]){
            int rev=16*(p%16)+p/16;
            for(int c=0;c<60;c++){
                unsigned K=0;
                for(unsigned z=initial.d[c];z;z&=z-1){
                    int i=__builtin_ctz(z),q=edge[c][i];
                    if(q!=rev&&!(cover[p]&cover[q]))K|=1u<<i;
                }keep[p].d[c]=K;
            }
        }
    }
    static void cut(Domain& dst,const Domain& src,const Domain& K){
        for(int i=0;i<64;i++)dst.d[i]=src.d[i]&K.d[i];
    }
    bool search(const Domain& av,U miss,int spent){
        nodes++;
        if(!miss){
            leaves++;
            if(spent!=63)return false;
            for(int i=0;i<16;i++)assert(f[i]!=i&&f[f[i]]!=i);
            for(auto &g:old)assert(agree(f,g)==1);
            for(int t=1;t<7;t++){
                F g=trans(f,t);assert(agree(f,g)==1&&agree(f,inv(g))==1);
            }
            witness=f;return true;
        }
        int sz=17,c=-1;
        for(U z=miss;z;z&=z-1){
            int k=__builtin_ctzll(z),n=__builtin_popcount(unsigned(av.d[k]));
            if(n<sz){c=k;sz=n;if(n<=1)break;}
        }
        for(unsigned z=av.d[c];z;z&=z-1){
            int p=edge[c][__builtin_ctz(z)],r=orb[p],i=ph[p];
            int a=gaps[i][bucket[r]],b=gaps[i][bucket[r^1]];
            if((a|b)&128)continue;
            int g=a|(b<<3);if(g&spent)continue;
            Domain next;cut(next,av,keep[p]);
            bucket[r]|=1<<i;f[p>>4]=p&15;
            bool ok=search(next,miss&~cover[p],spent|g);
            bucket[r]^=1<<i;if(ok)return true;
        }
        return false;
    }
    bool pin(int k){
        const int a=k<3?0:k<6?7:0;
        const int b=k<3?1+k:k<6?8+k-3:7+k-6;
        int p=16*a+14,q=16*14+b;
        assert(!(cover[p]&cover[q]));
        Domain av,tmp;cut(tmp,initial,keep[p]);cut(av,tmp,keep[q]);
        memset(bucket,0,sizeof(bucket));bucket[orb[p]]=1<<ph[p];
        int s=gaps[ph[q]][bucket[orb[q]]]|(gaps[ph[q]][bucket[orb[q]^1]]<<3);
        assert(s<64);bucket[orb[q]]|=1<<ph[q];f[a]=14;f[14]=b;
        return search(av,((U(1)<<60)-1)&~(cover[p]|cover[q]),s);
    }
};
int main(int argc,char**argv){
    readrecords(argv[1]);assert(records.size()==102826);gapsetup();
    int start=atoi(argv[2]),end=atoi(argv[3]),seconds=atoi(argv[4]);
    auto T=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-T).count();};
    int fail[13]{},retained=0,done=start;long long weighted[2]{},nodes=0,leaves=0;
    for(int i=start;i<end;i++){
        auto &xy=records[i];Extension E(xy);bool rejected=false;
        for(int k=0;k<13;k++)if(!E.pin(k)){
            fail[k]++;weighted[xy.m]+=xy.w;rejected=true;break;
        }
        if(!rejected){retained++;printf("ALL PINS NONEMPTY index=%d profile=%d\n",i,xy.p);}
        nodes+=E.nodes;leaves+=E.leaves;done=i+1;
        if((done-start)%10000==0){printf("progress next=%d seconds=%.2f\n",done,elapsed());fflush(stdout);}
        if((done-start)%64==0&&elapsed()>seconds)break;
    }
    printf("EXACT RANGE [%d,%d) first missing pin histogram:",start,done);
    for(int n:fail)printf(" %d",n);
    printf("\nall pins nonempty=%d weighted eliminated matched=%lld crossed=%lld nodes=%lld leaves=%lld seconds=%.2f\n",
           retained,weighted[1],weighted[0],nodes,leaves,elapsed());
}
'''
known = Path("/tmp/pencil7-mwf4f947/pairs.bin")
path = "-"
if known.is_file():
    assert sha256(known.read_bytes()).hexdigest() == "39c16fdfed933a27099dc9baca8b65df463d4488cea7df102298ac9fa03e0813"
    path = str(known)
with TemporaryDirectory(prefix="p7extend-") as tmp:
    cpp, exe = Path(tmp)/"run.cpp", Path(tmp)/"run"
    cpp.write_text(source)
    cxx = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cxx,"-O3","-march=native","-std=c++17",str(cpp),"-o",str(exe)],check=True)
    subprocess.run([str(exe),path,"0","102826","260"],check=True)
```
