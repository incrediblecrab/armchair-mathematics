```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# The working directory contained no pairing cache. Keep its unresolved count
# separate: the following computation tests only the specified new switches.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using M = uint32_t;
constexpr M FULL=(1u<<28)-1;
constexpr int SIG=(1<<13)-1;
M B(int i){return 1u<<i;}
int idx(M m){assert(m);return __builtin_ctz(m);}
int sizeM(M m){return __builtin_popcount(m);}
int seed[]={356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560};
struct G {
    M a[28]{},t[28]{};
    void add(int i,int j){assert(!(a[i]&B(j)));a[i]|=B(j);t[j]|=B(i);}
    void del(int i,int j){assert(a[i]&B(j));a[i]^=B(j);t[j]^=B(i);}
};
struct Edge{int u,v;};
struct Swap{int u,v,x,y;};
vector<Edge> h;
int eid[14][14],incident[13];
vector<Swap> swaps(int start){
    vector<Swap> out;
    for(int u=start;u<start+7;u++)for(int x=u+1;x<start+7;x++)
    for(int v=start;v<start+7;v++)for(int y=start;y<start+7;y++)
        if((seed[u]&B(v))&&(seed[x]&B(y))&&u!=y&&x!=v&&v!=y&&
           !(seed[u]&B(y))&&!(seed[x]&B(v)))out.push_back({u,v,x,y});
    return out;
}
void apply(G &f,Swap z,int d){
    int u=z.u+d,v=z.v+d,x=z.x+d,y=z.y+d;
    f.del(u,v);f.del(x,y);f.add(u,y);f.add(x,v);
}
G build(const G &f,int s){
    G g=f;
    for(int j=0;j<13;j++){
        int r=h[j].u,c=h[j].v+14*((s>>j)&1);
        g.add(r,c);g.add(r+14,(c+14)%28);
    }
    return g;
}
struct Match{
    const G &g;
    M R,C,freeC,seen,reach;
    int cm[28];
    Match(const G &g,int r,int c):g(g),R(FULL^g.t[c]),C(FULL^g.a[r]){
        assert(sizeM(R)==22&&sizeM(C)==22);
        for(int j=0;j<28;j++)cm[j]=((R&C)&B(j))?j:-1;
        freeC=C&~R;
    }
    bool aug(int i){
        reach|=B(i);
        M options=g.a[i]&C;
        if(M f=options&freeC){
            int j=idx(f);freeC^=B(j);cm[j]=i;return true;
        }
        while(M avail=options&~seen){
            int j=idx(avail);seen|=B(j);
            assert(cm[j]>=0);
            if(aug(cm[j])){cm[j]=i;return true;}
        }
        return false;
    }
    bool perfect(M &X,M &Y,int r,int c){
        for(M todo=R&~C;todo;todo&=todo-1){
            seen=reach=0;
            if(!aug(idx(todo))){
                X=reach|B(r);Y=(C&~seen)|B(c);
                assert(!(X&Y)&&sizeM(X|Y)==25);
                for(M z=X;z;z&=z-1){
                    int i=idx(z);
                    assert((g.a[i]&Y)==(i==r?B(c):0u));
                }
                return false;
            }
        }
        assert(!freeC);return true;
    }
    void verify(const G &other,int r,int c) const{
        assert((FULL^other.t[c])==R&&(FULL^other.a[r])==C);
        M used=0;
        for(M z=C;z;z&=z-1){
            int j=idx(z),i=cm[j];
            assert(i>=0&&(R&B(i))&&!(used&B(i))&&(other.a[i]&B(j)));
            used|=B(i);
        }
        assert(used==R);
    }
};
M flood(const M *a,M live){
    M front=B(idx(live)),done=front;
    while(front){
        M nxt=0;
        for(;front;front&=front-1)nxt|=a[idx(front)];
        front=nxt&live&~done;done|=front;
    }
    return done;
}
int main(){
    G base;
    for(auto &row:eid)fill(row,row+14,-1);
    for(int i=0;i<28;i++)base.add(i,i);
    for(int i=0;i<14;i++)for(int j=0;j<14;j++)if(seed[i]&B(j)){
        assert(i!=j);
        if(i>=7&&j<7){eid[i][j]=(int)h.size();h.push_back({i,j});}
        else {base.add(i,j);base.add(i+14,j+14);}
    }
    assert(h.size()==13);
    for(int i=0;i<13;i++)for(int j=0;j<13;j++)
        if(h[i].u==h[j].u||h[i].v==h[j].v)incident[i]|=1<<j;
    auto ps=swaps(0),qs=swaps(7);
    assert(ps.size()==43&&qs.size()==43);
    vector<M> deletions{0};
    for(int a=0;a<28;a++){
        deletions.push_back(B(a));
        for(int b=0;b<a;b++){
            deletions.push_back(B(a)|B(b));
            for(int c=0;c<b;c++)deletions.push_back(B(a)|B(b)|B(c));
        }
    }
    assert(deletions.size()==3683);
    long long certificates=0,excluded=0,survivors=0,valid=0,checks=0;
    long long widths[14]{},survivorPairs=0,badDel=0;
    int minC=10000,maxC=0;
    for(auto p:ps)for(auto q:qs){
        G f=base; apply(f,p,0);apply(f,q,14);
        array<unsigned char,8192> open;open.fill(1);
        int pairCert=0,pairSurv=0,pairExcluded=0;
        for(int s=0;s<8192;s++)if(open[s]){
            G g=build(f,s);
            M X[26]{},Y[26]{};
            bool ruled=false;
            for(int k=0;k<26&&!ruled;k++){
                int j=12-k/2,sh=k%2;
                int r=h[j].u+14*sh,c=h[j].v+14*(sh^((s>>j)&1));
                Match m(g,r,c);++checks;
                if(!m.perfect(X[k],Y[k],r,c))continue;
                m.verify(g,r,c);
                // Fix all signs determining the removed rows/columns, and
                // every sign used by an edge of this explicit perfect matching.
                int required=incident[j];
                for(M z=m.C;z;z&=z-1){
                    int col=idx(z),id=eid[m.cm[col]%14][col%14];
                    if(id>=0)required|=1<<id;
                }
                int free=SIG^required,anchor=s&required;
                // Every varying arc depends on just one bit. Checking the
                // opposite corner also checks each unfixed bit's other value.
                m.verify(build(f,s^free),r,c);
                ++widths[sizeM(free)];++certificates;++pairCert;
                for(int sub=free;;sub=(sub-1)&free){
                    int t=anchor|sub;
                    if(open[t]){open[t]=0;++pairExcluded;}
                    if(!sub)break;
                }
                ruled=true;
            }
            if(ruled)continue;
            open[s]=0;++pairSurv;++survivors;
            int failures=0;
            for(M S:deletions){
                M live=FULL^S;
                if(flood(g.a,live)!=live||flood(g.t,live)!=live)++failures;
            }
            badDel+=failures;
            if(failures)continue;
            ++valid;
            for(int i=0;i<28;i++){
                int out=sizeM(g.a[i])-1,in=sizeM(g.t[i])-1;
                assert((out==4&&in==5)||(out==5&&in==4));
            }
            if(valid<=3){
                printf("CANDIDATE swaps (%d,%d;%d,%d) (%d,%d;%d,%d), signing %d\n",
                       p.u,p.v,p.x,p.y,q.u,q.v,q.x,q.y,s);
                printf("Loopless row masks:");
                for(int i=0;i<28;i++)printf(" %u",g.a[i]^B(i));
                printf("\n(r,c,Xmask,Ymask,Smask):\n");
                for(int k=0;k<26;k++){
                    int j=12-k/2,sh=k%2;
                    printf("%d %d %u %u %u\n",h[j].u+14*sh,
                           h[j].v+14*(sh^((s>>j)&1)),X[k],Y[k],FULL^(X[k]|Y[k]));
                }
            }
        }
        assert(pairExcluded+pairSurv==8192);
        excluded+=pairExcluded;survivorPairs+=(pairSurv!=0);
        minC=min(minC,pairCert);maxC=max(maxC,pairCert);
    }
    printf("Switch pairs %zu; excluded signed graphs %lld; all-heavy survivors %lld in %lld pairs; verified candidates %lld; failed deletion sets across survivors %lld\n",
           ps.size()*qs.size(),excluded,survivors,survivorPairs,valid,badDel);
    printf("Residual tests %lld; verified matching cubes %lld; cubes per pair min/max %d/%d\n",
           checks,certificates,minC,maxC);
    printf("Free signing bits : number of matching certificates\n");
    for(int i=0;i<=13;i++)if(widths[i])printf("%d : %lld\n",i,widths[i]);
}
'''
with TemporaryDirectory() as td:
    d = Path(td)
    (d / "switch.cpp").write_text(src)
    subprocess.run(["c++", "-std=c++17", "-O3", str(d/"switch.cpp"),
                    "-o", str(d/"switch")], check=True)
    subprocess.run([str(d/"switch")], check=True, timeout=270)
```
