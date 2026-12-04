```python
from itertools import permutations, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Each run is self-contained. The shape strings are the six binary dependency
# codes enumerated in turn 1; retain every labeled lift of each marked shape.
shapes = ["345566777", "233455677", "123456777", "044556677", "023456677", "001234567"]
GL = [tuple((a if x&1 else 0) ^ (b if x&2 else 0) ^ (c if x&4 else 0)
            for x in range(8)) for a,b,c in permutations(range(1,8),3) if a^b != c]
jobs = []
for two in (1,0):
    for shape, word in enumerate(shapes):
        rows = list(map(int,word))
        aut = [g for g in GL if sorted(g[x] for x in rows) == rows]
        seen = set()
        for i in range(9):
            for j in (range(9) if two else [-1]):
                if i == j:
                    continue
                key = min((g[rows[i]],g[rows[j]] if two else -1) for g in aut)
                if key in seen:
                    continue
                seen.add(key)
                cap = [7]*9
                cap[i] = 5 if two else 4
                if two:
                    cap[j] = 6
                F = min((t for t in combinations(range(9),3)
                         if len({0,*(rows[k] for k in t)}) == 4
                         and rows[t[0]]^rows[t[1]]^rows[t[2]]),
                        key=lambda t:(sum(cap[k] for k in t),t))
                g = next(g for g in GL if tuple(g[rows[k]] for k in F)==(1,2,4))
                order = [k for k in range(9) if k not in F]+list(F)
                jobs.append([two,shape]+[g[rows[k]] for k in order]+[cap[k] for k in order])

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using namespace std;
using U=uint64_t;
using Mat=array<array<int,6>,3>;
using Cap=array<int,9>;
U bad[64][64][7];

template<class Emit> void lift(const Mat &b,int q,const Cap &cap,Emit emit) {
    U forbid[8]={};
    for(int x=0;x<=cap[6];++x) for(int y=0;y<=cap[7];++y)
    for(int z=0;z<=cap[8];++z) {
        int base=x+y+z,high=0,eligible=0;
        bool ok=true;
        for(int i=0;i<6;++i) {
            int a=b[0][i]*x+b[1][i]*y+b[2][i]*z,lo=a&(q-1);
            if(lo>cap[i]) {ok=false;break;}
            base+=lo;
            if(a&q) high |= 1<<i;
            if(lo+q<=cap[i]) eligible |= 1<<i;
        }
        if(!ok) continue;
        int v=(x&1)+2*(y&1)+4*(z&1);
        for(int t : {2*q,10*q}) {
            int diff=t-base;
            if(diff>=0 && diff<=6*q && diff%q==0)
                forbid[v] |= bad[high][eligible][diff/q];
        }
        if(forbid[0]&1) return;
    }
    int opts[3][32],n[3]={};
    for(int k=0;k<3;++k) {
        int sum=1;
        for(int a:b[k]) sum+=a;
        assert(sum%q==0);
        for(int d=0;d<64;++d)
            if(__builtin_parity(unsigned(d))==((sum/q)&1) && !(forbid[1<<k]>>d&1))
                opts[k][n[k]++]=d;
    }
    for(int i=0;i<n[0];++i) for(int j=0;j<n[1];++j) {
        int a=opts[0][i],c=opts[1][j];
        if(forbid[3]>>(a^c)&1) continue;
        for(int k=0;k<n[2];++k) {
            int d=opts[2][k];
            if((forbid[5]>>(a^d)&1)||(forbid[6]>>(c^d)&1)||(forbid[7]>>(a^c^d)&1)) continue;
            Mat m=b;
            int bits[3]={a,c,d};
            for(int s=0;s<3;++s) for(int r=0;r<6;++r) m[s][r]+=q*((bits[s]>>r)&1);
            emit(m);
        }
    }
}

constexpr unsigned mask=0x77777;
int nib(int i) {
    int a=0;
    for(int k=0;k<5;++k) a|=((i>>(3*k))&7)<<(4*k);
    return a;
}
inline int compact(unsigned u) {
#ifdef __BMI2__
    return _pext_u32(u,mask);
#else
    return (u&7)|((u&0x70)>>1)|((u&0x700)>>2)|((u&0x7000)>>3)|((u&0x70000)>>4);
#endif
}
int neg(int s) {return compact(0x88888-nib(s));}
int mult[32768][4],pm[32768][4];

struct DP { U r[41][512]; };
static DP basis,H,P,Q;
U hit[10][512];

void basisdp(const Cap &cap) {
    memset(&basis,0,sizeof basis);
    for(int v=0;v<32768;++v) {
        int lower=0;
        bool ok=true;
        for(int k=0;k<5;++k) {
            int u=(v>>(3*k))&7;
            if(u>cap[k+1]) {ok=false;break;}
            lower+=u;
        }
        if(ok) for(int z=0;z<=cap[0] && z+lower<=40;++z)
            basis.r[lower+z][v>>6]|=U(1)<<(v&63);
    }
}
// Include an optional block of w identical packets, represented by sum s.
void block(DP &dp,int w,int s) {
    int src[512],v=nib(s);
    for(int h=0;h<512;++h) src[h]=compact(nib(h<<6)+0x88888-v)>>6;
    int x=s&7, y=s&56;
    U lo=0x0101010101010101ULL*((1u<<x)-1);
    for(int j=40;j>=w;--j) {
        const U *p=dp.r[j-w]; U *out=dp.r[j];
        for(int k=0;k<512;++k) {
            U u=p[src[k]];
            u=(u<<y)|(u>>((-y)&63));
            out[k]|=((u<<x)&~lo)|((u>>(8-x))&lo);
        }
    }
}
void add(DP &dp,int s,int cap) {
    for(int k=1;cap;k*=2) {
        int w=min(k,cap);
        block(dp,w,mult[s][w<=3?w:0]); // replaced below for w=4
        cap-=w;
    }
}
inline bool get(const DP &dp,int j,int v) {return (dp.r[j][v>>6]>>(v&63))&1;}
inline bool has(int d,int v) {return (hit[d][v>>6]>>(v&63))&1;}
inline bool pairgood(int a,int b) {
    constexpr int p[9]={2,3,1,1,3,2,3,1,2},q[9]={2,3,3,1,1,3,2,2,1};
    for(int k=0;k<9;++k) {
        int v=compact(pm[a][p[k]]+pm[b][q[k]]);
        if(has(p[k]+q[k],v)) return false;
    }
    return true;
}
bool goodthird(const DP &dp,int c,int m) {
    for(int d=1;d<=m;++d) {
        int v=mult[c][d];
        if(get(dp,8-d,v)||get(dp,40-d,v)) return false;
    }
    return true;
}

struct Stats {
    long long m4=0,m8=0,one=0,active=0,pairs=0,trip=0,lightpairs=0,lighttrip=0,skipped=0;
    int maxone=0;
};
Stats stats[2][6];
void printH(int two,int shape,const Cap &cap,const Mat &b) {
    printf(" template=%d,%d cap=",two,shape);
    for(int x:cap) printf("%d",x);
    printf(" B=");
    for(auto &c:b) {for(int x:c) printf("%d",x);printf("/");}
}
void screen(int two,int shape,const Mat &b,const Cap &cap,Stats &st) {
    int labels[9]={0,1,8,64,512,4096,0,0,0};
    H=basis;
    for(int k=0;k<3;++k) {
        int s=0;
        for(int r=1;r<6;++r) s|=((-b[k][r])&7)<<(3*(r-1));
        labels[k+6]=s;
        add(H,s,cap[k+6]);
    }
    assert(!get(H,8,0) && !get(H,40,0));
    for(int d=1;d<=6;++d) for(int k=0;k<512;++k)
        hit[d][k]=H.r[8-d][k]|H.r[40-d][k];
    vector<int> A;
    // a,b,c encode NEGATIVES of physical labels; all 8^5 are tested.
    for(int a=0;a<32768;++a)
        if(!has(2,mult[a][2]) && !has(1,a) && !has(3,mult[a][3])) A.push_back(a);
    st.one+=A.size(); st.active+=!A.empty();
    st.maxone=max(st.maxone,int(A.size()));
    if(two && !A.empty()) {
        printf("heavy-loss single survivors"); printH(two,shape,cap,b);
        printf(" negative-IDs:"); for(int a:A) printf(" %d",a); puts("");
    }
    for(int i=0;i<(int)A.size();++i) for(int j=i;j<(int)A.size();++j) {
        int a=A[i],v=A[j];
        if(!pairgood(a,v)) continue;
        ++st.pairs;
        // Bound diagnostic work only if a large pair-survivor family appears.
        // Such a template is explicitly reported as incomplete.
        if(st.pairs>250) {++st.skipped;continue;}
        P=H; add(P,neg(a),3); add(P,neg(v),3);
        assert(!get(P,8,0) && !get(P,40,0));
        for(int k=j;k<(int)A.size();++k) if(goodthird(P,A[k],3)) {
            if(st.trip<3) {
                printf("full-capacity packet survivor"); printH(two,shape,cap,b);
                printf(" negative-IDs %d %d %d\n",a,v,A[k]);
            }
            ++st.trip;
        }
        if(!two) {
            Q=P;
            int mi=find(cap.begin(),cap.end(),4)-cap.begin();
            block(Q,1,labels[mi]); // restore medium packet when the loss is light
            if(get(Q,8,0)||get(Q,40,0)) continue;
            ++st.lightpairs;
            for(int c=0;c<32768;++c) if(goodthird(Q,c,2)) {
                if(st.lighttrip<3) {
                    printf("light-loss packet survivor"); printH(two,shape,cap,b);
                    printf(" negative-IDs %d %d %d\n",a,v,c);
                }
                ++st.lighttrip;
            }
        }
    }
}
int main() {
    setvbuf(stdout,nullptr,_IOLBF,0);
    for(int h=0;h<64;++h) for(int e=0;e<64;++e) for(int d=0;d<64;++d)
        if(!((h^d)&~e)) bad[h][e][__builtin_popcount(unsigned(h^d))]|=U(1)<<d;
    for(int a=0;a<32768;++a) for(int d=1;d<=3;++d) {
        int x=0;
        for(int k=0;k<5;++k) x|=((d*(a>>(3*k))&7)<<(4*k));
        pm[a][d]=x; mult[a][d]=compact(x);
    }
    int two,shape;
    while(scanf("%d%d",&two,&shape)==2) {
        int rows[9]; Cap cap,half;
        for(int &v:rows) scanf("%d",&v);
        for(int i=0;i<9;++i) {scanf("%d",&cap[i]);half[i]=cap[i]/2;}
        Mat b{};
        for(int k=0;k<3;++k) for(int r=0;r<6;++r) b[k][r]=(rows[r]>>k)&1;
        Stats &st=stats[two][shape];
        basisdp(cap);
        lift(b,2,half,[&](const Mat &v){
            ++st.m4;
            lift(v,4,cap,[&](const Mat &w){++st.m8;screen(two,shape,w,cap,st);});
        });
    }
    puts("loss shape mod4 mod8 active-H single-lights max-per-H pairs triples restored-pairs restored-triples skipped-pairs");
    for(int t:{1,0}) for(int s=0;s<6;++s) {
        auto &v=stats[t][s];
        printf("%d %d %lld %lld %lld %lld %d %lld %lld %lld %lld %lld\n",
               t,s,v.m4,v.m8,v.active,v.one,v.maxone,v.pairs,v.trip,v.lightpairs,v.lighttrip,v.skipped);
    }
}
'''
# Multiplication by four must also be coordinatewise, without inter-digit carry.
src = src.replace("block(dp,w,mult[s][w<=3?w:0]); // replaced below for w=4",
                  "block(dp,w,w==4 ? ((s & 011111)*4) : mult[s][w]);")
with TemporaryDirectory(prefix="packet9_") as tmp:
    p=Path(tmp)
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input="".join(" ".join(map(str,j))+"\n" for j in jobs),
                   text=True,check=True,timeout=275)
```
