```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import reduce
from operator import xor
from collections import Counter
import tempfile, pathlib, subprocess

work = pathlib.Path(tempfile.mkdtemp(prefix="rank5_packet_"))
def sm(a,b,c):
    return (0,a,b,a^b,c,a^c,b^c,a^b^c)
GL = [sm(*v) for v in permutations(range(1,8),3) if reduce(xor,v)]
def dot(w,c):
    return (w&c).bit_count()%2
seen, jobs = set(), []
orbit = -1
for C in combinations_with_replacement(range(8),9):
    if C in seen or reduce(xor,C) or min(sum(dot(w,c) for c in C) for w in range(1,8))<4:
        continue
    orbit += 1
    images = [tuple(sorted(g[c] for c in C)) for g in GL]
    seen.update(images)
    stab = [g for g,v in zip(GL,images) if v==C]
    cnt = Counter(C)
    F = next(f for f in combinations(range(9),3) if len(set(sm(*(C[i] for i in f))))==8)
    B = tuple(i for i in range(9) if i not in F)
    order = B+F
    P = [0,1,2,4,8,16]
    for j in range(3):
        w = next(w for w in range(1,8) if [dot(w,C[i]) for i in F]==[int(k==j) for k in range(3)])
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
        jobs.append((orbit,a,b,*P,*cap))
assert len(jobs)==60
(work/"jobs").write_text("".join(" ".join(map(str,j))+"\n" for j in jobs))

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
using namespace std;
using U=uint32_t;
U bit(int n){return U(1)<<n;}
U translate(U x,int d){
    if(d&1) x=((x&0x55555555u)<<1)|((x>>1)&0x55555555u);
    if(d&2) x=((x&0x33333333u)<<2)|((x>>2)&0x33333333u);
    if(d&4) x=((x&0x0f0f0f0fu)<<4)|((x>>4)&0x0f0f0f0fu);
    if(d&8) x=((x&0x00ff00ffu)<<8)|((x>>8)&0x00ff00ffu);
    if(d&16)x=(x<<16)|(x>>16);
    return x;
}
struct Low{int t[9],m,len,carry;};
static U tab[512][7][32];
int main(){
    ifstream in("jobs"); ofstream pass("passes");
    int o,a,b,P[9],cap[9],job=0,prev=-1;
    while(in>>o>>a>>b){
        for(int &v:P) in>>v;
        for(int &v:cap) in>>v;
        if(o!=prev){
            // tab[A][l][c]: attainable parity sums XOR c for a subset of A
            // of weight 2-l or 10-l. The base counts have length 4*l.
            int sig[512]={};
            for(int s=1;s<512;s++) sig[s]=sig[s&(s-1)]^P[__builtin_ctz(s)];
            for(int A=0;A<512;A++){
                U weights[11]={};
                for(int s=A;;s=(s-1)&A){
                    weights[__builtin_popcount(s)] |= bit(sig[s]);
                    if(!s)break;
                }
                for(int l=0;l<=6;l++){
                    U v=weights[10-l] | (l<=2?weights[2-l]:0u);
                    for(int c=0;c<32;c++)tab[A][l][c]=translate(v,c);
                }
            }
            prev=o;
        }
        int mark=int(min_element(cap,cap+9)-cap);
        assert(cap[mark]==4 || cap[mark]==5);
        // Pre-screen: doubled mod-4 solutions; only mark has half-capacity 2.
        bool ok[8][32];
        for(auto &r:ok)fill(r,r+32,true);
        for(int z=0;z<64;z++){
            int y[3]={z&3,(z>>2)&3,z>>4};
            int m=(y[0]&1)+2*(y[1]&1)+4*(y[2]&1);
            for(int x=0;x<32;x++){
                int t[9]={},s=0;
                for(int i=0;i<3;i++){t[6+i]=y[i];s+=y[i];}
                for(int j=0;j<5;j++){
                    int v=2*((x>>j)&1);
                    for(int i=0;i<3;i++)v+=y[i]*((P[6+i]>>j)&1);
                    s+=t[1+j]=(-v)&3;
                }
                t[0]=(-s)&3;
                if((s+t[0]==4 || s+t[0]==20) && t[mark]<=2)ok[m][x]=false;
            }
        }
        int middle=0,liftable=0; long long tops=0;
        for(int mid=0;mid<32768;mid++){
            int d[3]={mid&31,(mid>>5)&31,mid>>10};
            int xors[8]={};
            bool live=true;
            for(int m=0;m<8;m++){
                if(m)xors[m]=xors[m&(m-1)]^d[__builtin_ctz(m)];
                if(!ok[m][xors[m]]){live=false;break;}
            }
            if(!live)continue;
            middle++;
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
                    int t=(-v)&3;
                    carry|=(((v+t)>>2)&1)<<j;
                    s+=t;
                    if(t+4<=cap[1+j])A|=1<<(1+j);
                }
                int t0=(-s)&3;
                if(t0+4<=cap[0])A|=1;
                int m=(y[0]&1)+2*(y[1]&1)+4*(y[2]&1);
                good[m]&=~tab[A][(s+t0)/4][carry];
                if(!good[m] || (!m && !(good[0]&1))){live=false;break;}
            }
            if(!live)continue;
            U tx[3][32];
            for(int i=0;i<3;i++)for(int x=0;x<32;x++)tx[i][x]=translate(good[i+5],x);
            int nh=0;
            for(U q=good[1];q;q&=q-1){
                int h0=__builtin_ctz(q);
                for(U r=good[2]&translate(good[3],h0);r;r&=r-1){
                    int h1=__builtin_ctz(r);
                    U u=good[4]&tx[0][h0]&tx[1][h1]&tx[2][h0^h1];
                    nh+=__builtin_popcount(u);
                }
            }
            if(nh){
                liftable++;tops+=nh;
                pass<<job<<" "<<mid;
                for(int m=1;m<8;m++)pass<<" "<<good[m];
                pass<<"\n";
            }
        }
        printf("%d %d %d %d %d %d %lld\n",job,o,a,b,middle,liftable,tops);
        job++;
    }
}
'''
(work/"screen.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","screen.cpp","-o","screen"],cwd=work,check=True)
out = subprocess.check_output([str(work/"screen")],cwd=work,text=True,timeout=240)
(work/"stats").write_text(out)
agg = {}
for line in out.splitlines():
    job,o,a,b,m,l,h=map(int,line.split())
    key = (o,"4" if b<0 else "5,6")
    v=agg.setdefault(key,[0,0,0,0])
    for i,x in enumerate((1,m,l,h)): v[i]+=x
print("orbit/template: marked orbits, middle survivors, middle with a top survivor, heavy mod8 survivors")
for key,v in agg.items(): print(key,*v)
assert sum(v[1] for (o,t),v in agg.items() if t=="4")==30331
assert sum(v[1] for (o,t),v in agg.items() if t=="5,6")==86939
print("saved jobs, mask certificates and per-job totals in",work)
```
