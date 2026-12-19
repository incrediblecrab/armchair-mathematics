```python
import os, subprocess, tempfile
from pathlib import Path
from math import comb

work = Path(tempfile.mkdtemp(prefix="lx24_"))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint64_t;
using Wide=__uint128_t;
constexpr int W=69;
constexpr U P=7450580596923828125ULL; // 5^27
U invP,one,R2,pow5[28],small[30000],bc[75][75];
U add(U x,U y){U z=x+y;return z>=P?z-P:z;}
U sub(U x,U y){return x>=y?x-y:P-(y-x);}
U mul(U x,U y){
    Wide t=Wide(x)*y;
    U k=U(t)*invP;
    U z=U((t+Wide(k)*P)>>64);
    return z>=P?z-P:z;
}
U enc(U x){return mul(x%P,R2);}
int off[W+1][W+2],vp[W+3],limit;
vector<int> base;
vector<U> M,F;
using A=vector<int>;
long long slots=0, mcalls=0, fcount=0;
void layout(int rem,int cap){
    int s=W-rem;
    base.push_back(int(slots)-(s+2)/3);
    slots+=W/3-(s+2)/3+1;
    for(int x=2;x<=min(rem,cap);x++)layout(rem-x,x);
}
int idx(const A& a,int w){
    int r=0,rem=W;
    for(int d:a){
        if(d<=2)break;
        int x=d-1;
        r+=off[rem][x]; rem-=x;
    }
    return base[r]+w/3;
}
// For w=sum(d-1), M is the disconnected moment, scaled markwise by
// prod (2d+1)!! and by 2^(4w/3+3n). The scaling is multiplicative.
// Linear DVV on exp(free energy): joins get 8(2x+1), each ordered
// handle cut gets 1, and the two exceptional seeds are 32 and 1.
U moment(A a,int w){
    if(a.empty()){assert(w==0);return one;}
    sort(a.begin(),a.end(),greater<int>());
    const int d=a.back();
    int id=-1;
    if(d>=2){
        id=idx(a,w);
        if(M[id]!=UINT64_MAX)return M[id];
        ++mcalls;
    }
    a.pop_back();
    if(d==1){
        int sum=0;
        for(int x:a)sum+=2*x+1;
        return mul(small[8*sum+1],moment(a,w));
    }
    U z=0;
    for(int i=0,j;i<(int)a.size();i=j){
        int x=a[i];
        for(j=i+1;j<(int)a.size()&&a[j]==x;j++);
        if(d+x==0)continue;
        a[i]=d+x-1;
        z=add(z,mul(small[8*(j-i)*(2*x+1)],moment(a,w)));
        a[i]=x;
    }
    if(d==0){
        int zeros=count(a.begin(),a.end(),0);
        if(zeros>=2){
            a.resize(a.size()-2);
            z=add(z,mul(small[16*zeros*(zeros-1)],moment(a,w+3)));
        }
        return z;
    }
    for(int b=0;b<=d-2-b;b++){
        a.push_back(b);a.push_back(d-2-b);
        U u=moment(a,w-3);
        z=add(z,u);
        if(b!=d-2-b)z=add(z,u);
        a.pop_back();a.pop_back();
    }
    assert(id>=0);
    return M[id]=z;
}
struct Group{int x,m;};
// F is the connected cumulant. Fix the largest labelled mark on the
// left; both factors of every proper product have strictly lower weight.
struct Split{
    int w,gc=0,ones;
    Group gr[14];
    U ans=0;
    void rec(int i,int sl,int sr,int rl,int rr,U h){
        if(i==gc){
            int j=(3-sl%3)%3;
            for(;j<=ones;j+=3){
                int wl=sl+j, wr=sr+ones-j;
                if(!wr)continue;
                assert(wl+wr==w && wr%3==0);
                U f=F[base[rl]+wl/3],m=M[base[rr]+wr/3];
                assert(f!=UINT64_MAX && m!=UINT64_MAX);
                U t=mul(f,m);
                if(j && j!=ones)t=mul(t,bc[ones][j]);
                ans=add(ans,h==one?t:mul(h,t));
            }
            return;
        }
        auto [x,n]=gr[i];
        int right[35],r=rr;
        right[0]=r;
        for(int k=0;k<n;k++){r+=off[W-sr-k*x][x];right[k+1]=r;}
        for(int j=0;j<=n;j++){
            rec(i+1,sl+j*x,sr+(n-j)*x,rl,right[n-j],
                j&&j!=n?mul(h,bc[n][j]):h);
            if(j<n)rl+=off[W-sl-j*x][x];
        }
    }
    U calc(const A& a,int weight){
        w=weight;
        int x=a[0]-1;
        int i=1;
        while(i<(int)a.size() && a[i]>2){
            int j=i+1;while(j<(int)a.size() && a[j]==a[i])j++;
            gr[gc++]={a[i]-1,j-i};i=j;
        }
        ones=int(a.size())-i;
        if(x==1)rec(0,1,0,0,0,one);
        else rec(0,x,0,off[W][x],0,one);
        return ans;
    }
};
long long hist[72][80],tested[72],uncertain[72],excess=0;
A a;
void process(int w){
    int n=a.size();
    if(w==W && n%5!=3)return;
    U m=moment(a,w);
    Split split;
    U f=sub(m,split.calc(a,w));
    F[idx(a,w)]=f;
    fcount++;
    if(w!=W)return;
    U residue=mul(f,1);
    int v=0;while(v<27 && residue%pow5[v+1]==0)v++;
    int u=0;for(int d:a)u+=vp[d];
    tested[n]++;
    if(v==27 && u-12>27){uncertain[n]++;return;}
    if(v<27 && u-v>12){
        if(!excess++){
            printf("EXCESS scaled residue %llu, vdf %d, tuple:",(unsigned long long)residue,u);
            for(int d:a)printf(" %d",d);
            puts("");fflush(stdout);
        }
    }
    if(v<27 || u<=27)hist[n][max(0,u-v)]++;
}
void gen(int rem,int cap,int w){
    if(!rem){process(w);return;}
    if((int)a.size()>=limit || (limit-(int)a.size())*cap<rem)return;
    for(int x=min(cap,rem);x>=1;x--){
        a.push_back(x+1);gen(rem-x,x,w);a.pop_back();
    }
}
int main(int argc,char**argv){
    limit=argc>1?atoi(argv[1]):8;
    U inv=1;for(int j=0;j<6;j++)inv*=2-P*inv;
    invP=-inv;
    one=U((Wide(1)<<64)%P);R2=U(Wide(one)*one%P);
    pow5[0]=1;for(int j=1;j<=27;j++)pow5[j]=pow5[j-1]*5;
    assert(pow5[27]==P && enc(1)==one);
    for(int j=0;j<30000;j++)small[j]=enc(j);
    for(int n=0;n<75;n++){
        bc[n][0]=bc[n][n]=one;
        for(int j=1;j<n;j++)bc[n][j]=add(bc[n-1][j],bc[n-1][j-1]);
    }
    for(int d=1;d<W+3;d++){
        vp[d]=vp[d-1];int t=2*d+1;
        while(t%5==0){vp[d]++;t/=5;}
    }
    for(int rem=0;rem<=W;rem++){
        off[rem][2]=1;
        for(int x=2;x<=W;x++)
            off[rem][x+1]=off[rem][x]+(rem>=x?off[rem-x][x+1]:0);
    }
    layout(W,W);
    assert(base.size()==size_t(off[W][W+1]));
    M.assign(slots,UINT64_MAX);F.assign(slots,UINT64_MAX);
    printf("dense high keys %zu, slots each %lld\n",base.size(),slots);
    fflush(stdout);
    auto start=chrono::steady_clock::now();
    for(int w=3;w<=W;w+=3){
        gen(w,w,w);
        if(w%15==0 || w==W){
            printf("weight %d moments %lld cumulants %lld wall %.2f\n",w,mcalls,fcount,
                   chrono::duration<double>(chrono::steady_clock::now()-start).count());
            fflush(stdout);
        }
    }
    for(int n=3;n<=limit;n+=5){
        printf("length %d total %lld unresolved %lld histogram",n,tested[n],uncertain[n]);
        for(int j=0;j<80;j++)if(hist[n][j])printf(" %d:%lld",j,hist[n][j]);
        puts("");
    }
    printf("excess %lld\n",excess);
}
'''
(work/"scan.cpp").write_text(src)
exe=work/"scan"
subprocess.run(["g++","-std=c++17","-O3","-o",str(exe),str(work/"scan.cpp")],check=True)
print("worker",work,flush=True)
subprocess.run([str(exe),"8"],check=True,timeout=265)
```
