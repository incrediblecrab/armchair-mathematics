```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Rebuild the projections in this run; no files from earlier runs are needed.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;
using Rows=array<U,32>;
using Word=array<int,32>;
using Trie=vector<array<int,3>>;
U bit(int i){return U(1)<<i;}
U low(int i){return bit(i)-1;}
bool avoids(const Rows &r,int n){
    int R[32]; fill_n(R,n,1);
    for(int i=n-2;i>=0;--i){
        int L=1; U b=r[i]>>(i+1);
        for(int j=i+1;j<n;++j,b>>=1){
            if(b&1){
                int old=L;
                L=max(L,1+R[j]); R[j]=max(R[j],1+old);
                if(L>=10 || R[j]>=10)return false;
            }
        }
    }
    return true;
}
Rows makecore(const Word &w,int n,int k,bool anchor,int sink=-1){
    Rows r{};
    auto lin=[&](int i){return i>=k?i-k:n-k+int(anchor)+i;};
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)
        if(w[i]>=w[j] || i==sink){
            int p=lin(i),q=lin(j);
            r[p]|=bit(q); r[q]|=bit(p);
        }
    return r;
}
Trie pairs(int a,int b){
    int n=a+b; Trie T(1); Word w{}; int count=0;
    for(U B=0;B<bit(n);++B){
        if(__builtin_popcount(B)!=b)continue;
        int e=0; bool good=true;
        for(int i=0;i<n;++i){
            w[i]=(B>>i)&1; e+=2*w[i]-1;
            if(a+e>9)good=false;
        }
        if(!good)continue;
        for(int k=0;k<=n;++k)if(avoids(makecore(w,n,k,false),n)){
            int p=0; ++count;
            auto add=[&](int v){
                if(!T[p][v]){int z=T.size(); T[p][v]=z; T.push_back({});}
                p=T[p][v];
            };
            for(int i=0;i<=n;++i){if(i==k)add(2); if(i<n)add(w[i]);}
        }
    }
    assert(count==((a==b)?476:856)); return T;
}
bool attainable(const Word &w,int n,int sink=-1){
    bool available[3]={};
    for(int i=0;i<n;++i){
        if(w[i] && !available[w[i]-1])return false;
        if(i!=sink)available[w[i]]=true;
    }
    return true;
}
array<long long,3> independent(const Rows &r,int n){
    long long t[32][32]{},s[2]={},C=0;
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)t[i][j]=(r[i]>>j)&1;
    for(int l=3;l<=10;++l){
        long long u[32][32]{};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)if((r[i]>>j)&1)
            for(int h=min(i,j)+1;h<max(i,j);++h)u[i][j]+=t[j][h];
        copy(&u[0][0],&u[0][0]+1024,&t[0][0]);
    }
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)s[i>j]+=t[i][j];
    auto blue=[&](int i,int j){return !(r[i]&bit(j));};
    for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)if(blue(a,b))
    for(int c=b+1;c<n;++c)if(blue(b,c))
    for(int d=c+1;d<n;++d)if(blue(c,d))
    for(int e=d+1;e<n;++e)C+=blue(d,e)&&blue(a,e);
    return {s[0],s[1],C};
}
Rows insertx(const Rows &base,int n,int h,U neighborsRed){
    Rows r{}; U m=low(h);
    auto shift=[&](U x){return (x&m)|((x&~m)<<1);};
    for(int i=0;i<n;++i)
        r[i+(i>=h)]=shift(base[i])|(((neighborsRed>>i)&1)<<h);
    r[h]=shift(neighborsRed);return r;
}
struct Run{
    int a,b,c,n; Word w{}; const Trie &A,&B,&C;
    int projection=0,corecount=0,valid=0,checks=0;
    long long modes[3]{},gapcount[32]{},hist[32]{},multimode=0;
    void visit(int p,int q,int r,int d,int k){
        if(d==n && k>=0){test(k);return;}
        auto x=A[p],y=B[q],z=C[r];
        if(x[0]&&y[0]){w[d]=0;visit(x[0],y[0],r,d+1,k);}
        if(x[1]&&z[0]){w[d]=1;visit(x[1],q,z[0],d+1,k);}
        if(y[1]&&z[1]){w[d]=2;visit(p,y[1],z[1],d+1,k);}
        if(k<0&&x[2]&&y[2]&&z[2])visit(x[2],y[2],z[2],d,d);
    }
    void test(int k){
        ++projection;
        Rows base=makecore(w,n,k,true);
        if(!avoids(base,n+1))return;
        ++corecount;
        if(!attainable(w,n))return;
        ++valid;
        int anchor=n-k;
        auto lin=[&](int i){return i>=k?i-k:n-k+1+i;};
        U all=low(n+1),level[3]{},pre=0;
        for(int i=0;i<n;++i)level[w[i]]|=bit(lin(i));
        int feasible=0;
        for(int h=0;h<=n+1;++h){
            int t=h<=n-k?k+h:h-(n-k+1);
            if(h==0){pre=0;for(int i=0;i<t;++i)pre|=bit(lin(i));}
            else if(h==anchor+1)pre=0;
            else pre|=bit(h-1);
            U post=all&~(pre|bit(anchor));
            int nm=0;
            for(int mode=0;mode<3;++mode){
                U blue;int extra=-1;
                if(mode==0)blue=pre;
                else if(mode==1)blue=post;
                else{
                    // With neighbors on both sides, preceding ones are sources,
                    // following ones sinks. All sinks are a red clique.
                    if(b==9 && c==9)continue;
                    blue=(pre&level[0])|(post&level[2]);
                    if(c==8){
                        // At most one extra sink. It must hit the full middle
                        // clique in BOTH path orientations, hence is the
                        // reflected partner of x in the sorted ten vertices.
                        int xr=__builtin_popcount(level[1]&low(h)), yr=9-xr;
                        int index=yr-(yr>xr);
                        U z=level[1];while(index--)z&=z-1;
                        int lp=__builtin_ctz(z);
                        if(!(post&bit(lp)))continue;
                        extra=lp<anchor?k+lp:lp-anchor-1;
                        if(!attainable(w,n,extra))continue;
                        blue|=bit(lp);
                    }
                    if(!(blue&pre) || !(blue&post))continue;
                }
                if((a==9 && !(blue&level[0])) ||
                   (b==9 && !(blue&level[1])) ||
                   (c==9 && !(blue&level[2])))continue;
                const Rows &g=extra<0?base:makecore(w,n,k,true,extra);
                auto r=insertx(g,n+1,h,all^blue);
                bool ok=avoids(r,n+2);
                if(valid%8191==1 && h%7==0){
                    auto v=independent(r,n+2);
                    assert(v[2]==0 && ok==(v[0]+v[1]==0));++checks;
                }
                if(ok){++modes[mode];++nm;}
            }
            if(nm){++feasible;++gapcount[t];}
            if(nm>1)++multimode;
        }
        ++hist[feasible];
    }
    void go(){
        visit(0,0,0,0,-1);
        printf("%d%d%d projected=%d red-compatible=%d rank-realizable=%d direct-checks=%d\n",
               a,b,c,projection,corecount,valid,checks);
        printf("single outsider feasible word-cut-linear-gaps by mode prefix/suffix/mixed: %lld %lld %lld; multiple modes %lld\n",
               modes[0],modes[1],modes[2],multimode);
        printf("union histogram (#linear gaps : #word-cuts):");
        for(int i=0;i<32;++i)if(hist[i])printf(" %d:%lld",i,hist[i]);
        printf("\nunion by cyclic insertion index t:");
        for(int i=0;i<=n;++i)printf(" %lld",gapcount[i]);
        puts("");fflush(stdout);
    }
};
int main(){
    auto X=pairs(9,9),Y=pairs(8,9),Z=pairs(9,8);
    Run{9,9,9,27,{},X,X,X}.go(); Run{8,9,9,26,{},Y,Y,X}.go();
    Run{9,8,9,26,{},Z,X,Y}.go(); Run{9,9,8,26,{},X,Z,Z}.go();
}
'''
with TemporaryDirectory() as d:
    p = Path(d)
    (p / "test.cpp").write_text(src)
    subprocess.run(["c++", "-std=c++17", "-O3", str(p/"test.cpp"), "-o", str(p/"test")], check=True)
    subprocess.run([str(p/"test")], check=True)
```
