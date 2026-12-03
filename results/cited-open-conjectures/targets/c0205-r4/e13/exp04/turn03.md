```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Check for task-named cache artifacts, including hidden ones, without
# traversing any shared temporary directory or another user's workspace.
print("Local cache candidates:", sorted(
    p.name for p in Path.cwd().iterdir()
    if any(w in p.name.lower() for w in ("cache", "pair", "lift", "k4n28"))
), flush=True)

# Quantify how close the excluded opposite-sheet family gets. Score each
# fixed signing by the number of its 26 heavy arcs with a sole-entry cut.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using M=uint32_t;
using W=uint64_t;
constexpr M FULL=(1u<<28)-1;
constexpr int SIG=8191;
M B(int i){return M(1)<<i;}
int ix(M x){return __builtin_ctz(x);}
int pop(M x){return __builtin_popcount(x);}
const int seed[]={356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560};
struct Edge{int u,v;};
struct Swap{int u,v,x,y;};
struct G{
    M a[28]{},t[28]{};
    void add(int i,int j){a[i]|=B(j);t[j]|=B(i);}
    void del(int i,int j){assert(a[i]&B(j));a[i]^=B(j);t[j]^=B(i);}
};
vector<Edge> h;
int eid[14][14],incident[13];
G graphs[8192];
W low[64][64];
vector<Swap> switches(int lo){
    vector<Swap> w;
    for(int u=lo;u<lo+7;u++)for(int x=u+1;x<lo+7;x++)
    for(int v=lo;v<lo+7;v++)for(int y=lo;y<lo+7;y++)
        if((seed[u]&B(v))&&(seed[x]&B(y))&&u!=y&&x!=v&&v!=y&&
           !(seed[u]&B(y))&&!(seed[x]&B(v)))w.push_back({u,v,x,y});
    return w;
}
void apply(G &g,Swap w,int sh){
    int d=14*sh,u=d+w.u,v=d+w.v,x=d+w.x,y=d+w.y;
    g.del(u,v);g.del(x,y);g.add(u,y);g.add(x,v);
}
struct Residual{
    const G &g;
    M R,C,freeC,seen,reach;
    int mate[28];
    Residual(const G &g,int r,int c):g(g),R(FULL^g.t[c]),C(FULL^g.a[r]),freeC(C&~R){
        assert(pop(R)==22&&pop(C)==22);
        for(M z=C;z;z&=z-1){int j=ix(z);mate[j]=(R&B(j))?j:-1;}
    }
    bool augment(int i){
        reach|=B(i);
        M options=C&g.a[i];
        if(M f=options&freeC){int j=ix(f);freeC^=B(j);mate[j]=i;return true;}
        while(M avail=options&~seen){
            int j=ix(avail);seen|=B(j);
            if(augment(mate[j])){mate[j]=i;return true;}
        }
        return false;
    }
    bool findCut(int r,int c,M &X,M &Y){
        for(M z=R&~C;z;z&=z-1){
            seen=reach=0;
            if(!augment(ix(z))){
                X=reach|B(r);Y=(C&~seen)|B(c);
                assert(!(X&Y)&&pop(X|Y)==25);return true;
            }
        }
        assert(!freeC);return false;
    }
    void verify(const G &z,int r,int c)const{
        assert(R==(FULL^z.t[c])&&C==(FULL^z.a[r]));
        M used=0;
        for(M b=C;b;b&=b-1){
            int j=ix(b),i=mate[j];
            assert(i>=0&&(z.a[i]&B(j))&&!(used&B(i)));used|=B(i);
        }
        assert(used==R);
    }
};
void verifyCut(const G &g,int r,int c,M X,M Y){
    for(M b=X;b;b&=b-1){
        int i=ix(b);assert((g.a[i]&Y)==(i==r?B(c):0));
    }
}
M flood(const M *a,M live){
    M front=live&-live,seen=front;
    while(front){
        M nxt=0;
        for(;front;front&=front-1)nxt|=a[ix(front)];
        front=nxt&live&~seen;seen|=front;
    }
    return seen;
}
int main(int argc,char **argv){
    int start=argc>1?atoi(argv[1]):0;
    G base;
    for(auto &row:eid)fill(row,row+14,-1);
    for(int i=0;i<28;i++)base.add(i,i);
    for(int i=0;i<14;i++)for(int j=0;j<14;j++)if(seed[i]&B(j)){
        if(i>=7&&j<7){eid[i][j]=int(h.size());h.push_back({i,j});}
        else {base.add(i,j);base.add(i+14,j+14);}
    }
    assert(h.size()==13);
    for(int i=0;i<13;i++)for(int j=0;j<13;j++)
        if(h[i].u==h[j].u||h[i].v==h[j].v)incident[i]|=1<<j;
    for(int mask=0;mask<64;mask++)for(int v=0;v<64;v++)
        low[mask][v&mask]|=W(1)<<v;
    auto ps=switches(0),qs=switches(7);
    assert(ps.size()==43&&qs.size()==43);
    vector<M> dels{0};
    for(int a=0;a<28;a++){
        dels.push_back(B(a));
        for(int b=0;b<a;b++){
            dels.push_back(B(a)|B(b));
            for(int c=0;c<b;c++)dels.push_back(B(a)|B(b)|B(c));
        }
    }
    assert(dels.size()==3683);
    long long hist[27]{},certs[2]{};
    G bestG;int best=-1,bp=-1,bq=-1,bs=-1,end=start;
    auto t0=chrono::steady_clock::now();
    for(int pi=start;pi<43;pi++){
        for(int qi=0;qi<43;qi++){
            G f=base;apply(f,ps[pi],0);apply(f,qs[qi],1);
            for(int s=0;s<8192;s++){
                G &g=graphs[s];g=f;
                for(int e=0;e<13;e++){
                    int r=h[e].u,c=h[e].v+14*((s>>e)&1);
                    g.add(r,c);g.add(r+14,(c+14)%28);
                }
            }
            array<unsigned char,8192> score{};
            for(int e=0;e<13;e++)for(int sh=0;sh<2;sh++){
                W todo[128],cuts[128]{};
                fill(todo,todo+128,~W(0));
                for(int i=0;i<128;i++)while(todo[i]){
                    int s=64*i+__builtin_ctzll(todo[i]);
                    int r=h[e].u+14*sh,c=h[e].v+14*(sh^((s>>e)&1));
                    const G &g=graphs[s];Residual m(g,r,c);
                    M X=0,Y=0;bool cut=m.findCut(r,c,X,Y);
                    int req;
                    if(cut){
                        req=1<<e;
                        for(int j=0;j<13;j++)for(int z=0;z<2;z++){
                            int u=h[j].u+14*z,v=h[j].v+14*(1^z^((s>>j)&1));
                            if((X&B(u))&&(Y&B(v)))req|=1<<j;
                        }
                        verifyCut(g,r,c,X,Y);verifyCut(graphs[s^(SIG^req)],r,c,X,Y);
                    }else{
                        req=incident[e];
                        for(M b=m.C;b;b&=b-1){
                            int v=ix(b),j=eid[m.mate[v]%14][v%14];
                            if(j>=0)req|=1<<j;
                        }
                        m.verify(g,r,c);m.verify(graphs[s^(SIG^req)],r,c);
                    }
                    certs[cut]++;
                    int hi=(SIG^req)>>6,anchor=(s&req)>>6;
                    W bits=low[req&63][s&req&63];
                    for(int sub=hi;;sub=(sub-1)&hi){
                        int k=anchor|sub;
                        if(cut){assert(!(bits&~todo[k]&~cuts[k]));cuts[k]|=bits;}
                        else assert(!(bits&cuts[k]));
                        todo[k]&=~bits;if(!sub)break;
                    }
                }
                for(int i=0;i<128;i++)for(W z=cuts[i];z;z&=z-1)
                    score[64*i+__builtin_ctzll(z)]++;
            }
            for(int s=0;s<8192;s++){
                int v=score[s];++hist[v];
                if(v>best){best=v;bp=pi;bq=qi;bs=s;bestG=graphs[s];}
            }
        }
        end=pi+1;
        if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>215)break;
    }
    printf("Completed P switch indices [%d,%d), all 43 Q switches. Histogram (score,count):",start,end);
    for(int i=0;i<=26;i++)if(hist[i])printf(" (%d,%lld)",i,hist[i]);
    printf("\nVerified perfect-matching cubes %lld; sole-entry-cut cubes %lld.\n",certs[0],certs[1]);
    auto p=ps[bp],q=qs[bq];
    printf("First maximum %d: indices %d,%d; P (%d,%d;%d,%d), Q (%d,%d;%d,%d); signing %d.\n",
           best,bp,bq,p.u,p.v,p.x,p.y,q.u,q.v,q.x,q.y,bs);
    int fail[4]{};
    for(M S:dels){
        M live=FULL^S;
        if(flood(bestG.a,live)!=live||flood(bestG.t,live)!=live)++fail[pop(S)];
    }
    printf("First maximum: failed deletions by size 0..3: %d %d %d %d\n",fail[0],fail[1],fail[2],fail[3]);
    if(fail[0]+fail[1]+fail[2]+fail[3]==0){
        int critical=0,heavyCritical=0;
        for(int r=0;r<28;r++)for(M z=bestG.a[r]&~B(r);z;z&=z-1){
            int c=ix(z);bestG.del(r,c);bool found=false;
            for(M S:dels)if(!(S&(B(r)|B(c)))){
                M live=FULL^S;
                if(flood(bestG.a,live)!=live||flood(bestG.t,live)!=live){found=true;break;}
            }
            bestG.add(r,c);critical+=found;heavyCritical+=found&&(r%14>=7)&&(c%14<7);
        }
        assert(heavyCritical==best);
        printf("Direct arc-deletion replay: %d/126 critical arcs, %d/26 critical heavy arcs.\n",
               critical,heavyCritical);
    }
}
'''
with TemporaryDirectory() as td:
    d = Path(td)
    (d / "scores.cpp").write_text(src)
    subprocess.run(["c++", "-std=c++17", "-O3", str(d/"scores.cpp"),
                    "-o", str(d/"scores")], check=True)
    subprocess.run([str(d/"scores"), "0"], check=True, timeout=278)
```
