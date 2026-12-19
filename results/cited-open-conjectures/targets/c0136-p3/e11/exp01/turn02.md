```python
from pathlib import Path
import tempfile, subprocess, shutil, time
from math import factorial, prod

work = Path(tempfile.mkdtemp(prefix="dvv23_", dir=".")).resolve()
src = work / "scan.cpp"
src.write_text(r'''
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
using W=__uint128_t;
constexpr U B=244140625; // 5^12
struct Num { uint32_t d[5]{}; };
struct Acc {
    W t[5]{};
    void add(const Num &x,U c) {
        for(int i=0;i<5;i++) t[i]+=(W)x.d[i]*c;
    }
    void pairadd(const Num &a,const Num &b,U c) {
        for(int i=0;i<5;i++){
            U v=0;
            for(int j=0;j<=i;j++) v+=(U)a.d[j]*b.d[i-j];
            t[i]+=(W)v*c;
        }
    }
    Num finish() const {
        Num n; W carry=0;
        for(int i=0;i<5;i++){
            W v=t[i]+carry;
            carry=v/B; n.d[i]=(uint32_t)(v-carry*B);
        }
        return n;
    }
};
static int P[68][68],inc[68][68][68],vf[68];
static U choose_[68][68];
static Num df[69];
static vector<Num> tab[67];
struct Group {int x,m;};
struct Groups {int k=0; Group v[12];};
static Num get(const Groups &G,int skip,int a=0,int b=0){
    int w=0,r=0;
    auto put=[&](int x,int m){
        r+=inc[x][m][w]; w+=x*m;
    };
    if(a>b) swap(a,b);
    int ins[3]={a,b,100},j=0;
    while(ins[j]==0) j++;
    for(int i=0;i<G.k;i++){
        int x=G.v[i].x;
        while(ins[j]<x) put(ins[j++],1);
        put(x,G.v[i].m-(i==skip));
    }
    while(j<2) put(ins[j++],1);
    return tab[w][r];
}
struct Split {
    const Groups &G; int a,b,g,n,forced;
    Acc bins[24]{};
    void walk(int i,int wl,int wr,int rl,int rr,int nl,U c){
        if(i==G.k){
            int hg=wl+(a==0?2:3);
            if(hg%3) return;
            int h=hg/3;
            if(a==1) c*=nl==0?3:3*(2*h-2+nl);
            int nr=n-1-nl;
            if(b==1) c*=nr==0?3:3*(2*(g-h)-2+nr);
            bins[h].pairadd(tab[wl][rl],tab[wr][rr],c);
            return;
        }
        int x=G.v[i].x,m=G.v[i].m,f=(i==forced);
        for(int j=f;j<=m;j++){
            walk(i+1,wl+j*x,wr+(m-j)*x,
                 rl+inc[x][j][wl],rr+inc[x][m-j][wr],nl+j,
                 c*choose_[m-f][j-f]);
        }
    }
    void run(Acc &out){
        int l=max(0,a-1), r=max(0,b-1);
        // Equal node exponents: put one specific remaining label on the left,
        // cancelling the 1/2 by exchanging the two components.
        if(a==b){
            forced=0;
            for(int i=1;i<G.k;i++) if(G.v[i].m<=G.v[forced].m) forced=i;
        }
        walk(0,l,r,inc[l][1][0],inc[r][1][0],0,1);
        if(n<=45){
            // A digit convolution is < 2^59. Total split multiplicity
            // is <= 2^(n-1); genus binomials are < 2^21. A dilaton
            // occurs only for n<=33, two only for n<=22.
            for(int h=1;h<g;h++) for(int i=0;i<5;i++)
                out.t[i]+=bins[h].t[i]*choose_[g][h];
        } else {
            for(int h=1;h<g;h++) out.add(bins[h].finish(),choose_[g][h]);
        }
    }
};
static long long cnt[67]{},hits[67]{},excess=0;
static int best[67],vals5[61]{};
static int curW,reverseParts[68],nextRank;
static bool logWitness=false;
static void printnum(Num v){
    for(auto x:v.d) printf(" %u",x);
}
static int val(Num v){
    for(int i=0;i<5;i++) if(v.d[i]){
        int e=12*i; U x=v.d[i]; while(x%5==0){x/=5;e++;} return e;
    }
    return 60;
}
static void row(int n){
    int w=curW,z=w%3,g=1+(w-z)/3;
    Groups G;
    for(int i=n-1;i>=0;i--){
        int x=reverseParts[i];
        if(G.k && G.v[G.k-1].x==x) G.v[G.k-1].m++;
        else G.v[G.k++]={x,1};
    }
    Num res;
    if(z){
        if(w==1) res=df[2];
        else{
            Acc out;
            for(int i=0;i<G.k;i++){
                int x=G.v[i].x;
                U c=(2*x+3)*G.v[i].m;
                if(x==1) c*=3*(2*g-2+n+z-2);
                out.add(get(G,i,x-1),c);
            }
            res=out.finish();
        }
    } else if(n==1) res=df[w+1];
    else{
        int x=G.v[0].x;
        if(--G.v[0].m==0){
            for(int i=1;i<G.k;i++) G.v[i-1]=G.v[i];
            G.k--;
        }
        Acc out;
        for(int i=0;i<G.k;i++){
            int y=G.v[i].x;
            out.add(get(G,i,x+y),(2*y+3)*G.v[i].m);
        }
        for(int a=0;a<=(x-1)/2;a++){
            int b=x-1-a, nchild=n+1;
            U c=(a==b?12:24)*g;
            if(a==1) {c*=3*(2*(g-1)-2+nchild-1); nchild--;}
            if(b==1) c*=3*(2*(g-1)-2+nchild-1);
            out.add(get(G,-1,max(0,a-1),max(0,b-1)),c);
            Split s{G,a,b,g,n,-1}; s.run(out);
        }
        res=out.finish();
    }
    tab[w][nextRank--]=res;
    if(w==66){
        int vc=4;
        for(int i=0;i<n;i++) vc+=vf[reverseParts[i]+1];
        int k=vc-11; assert(k<=59);
        int e=vc-val(res);
        cnt[n]++; best[n]=max(best[n],e); hits[n]+=e==11;
        if(n==5 && e>=0 && e<=60) vals5[e]++;
        if(e>11 || (n==12 && reverseParts[0]==55 && reverseParts[1]==1)){
            if(e>11) excess++;
            if(e<=11 || excess<=3){
                printf("CERT n=%d k=%d exponent=%d D:",n,k,e);
                for(int i=n-1;i>=0;i--) printf(" %d",reverseParts[i]+1);
                printf(" ; digits:"); printnum(res); puts(""); fflush(stdout);
            }
        }
    }
}
static void enumerate(int rest,int bound,int n){
    if(!rest){row(n);return;}
    for(int x=min(rest,bound);x>=1;x--){
        reverseParts[n]=x; enumerate(rest-x,x,n+1);
    }
}
int main(){
    setbuf(stdout,nullptr);
    auto start=chrono::steady_clock::now();
    for(int n=0;n<=66;n++){
        choose_[n][0]=choose_[n][n]=1;
        for(int j=1;j<n;j++) choose_[n][j]=choose_[n-1][j]+choose_[n-1][j-1];
    }
    for(int j=0;j<=67;j++) P[0][j]=1;
    for(int j=1;j<=67;j++) for(int w=1;w<=66;w++)
        P[w][j]=P[w][j-1]+(w>=j?P[w-j][j]:0);
    for(int x=1;x<=66;x++) for(int s=0;s<=66;s++)
        for(int m=1;s+x*m<=66;m++)
            inc[x][m][s]=inc[x][m-1][s]+P[s+x*m][x-1];
    df[0].d[0]=1;
    for(int j=1;j<=67;j++){
        Acc u; u.add(df[j-1],2*j+1); df[j]=u.finish();
        vf[j]=vf[j-1]; for(int k=2*j+1;k%5==0;k/=5) vf[j]++;
    }
    fill(best,best+67,-100);
    tab[0].resize(1); tab[0][0].d[0]=1;
    for(int w=1;w<=66;w++){
        curW=w; tab[w].resize(P[w][66]); nextRank=P[w][66]-1;
        enumerate(w,w,0); assert(nextRank==-1);
        if(w==12 || w==63 || w==66){
            Groups G;
            if(w==12){G.v[0]={1,2};G.v[1]={3,1};G.v[2]={7,1};G.k=3;}
            else {G.v[0]={1,11};G.v[1]={w-11,1};G.k=2;}
            printf("CHECK %d",w); printnum(get(G,-1)); puts("");
        }
        if(w>=42 && w%3==0)
            printf("layer %d seconds %.2f\n",w,chrono::duration<double>(chrono::steady_clock::now()-start).count());
    }
    for(int n=10;n<=65;n+=5)
        printf("LENGTH %d scanned %lld maximum %d attaining %lld\n",n,cnt[n],best[n],hits[n]);
    printf("FIVEMARK"); for(int i=1;i<=8;i++) printf(" %d",vals5[i]); puts("");
    long long total=0,attain=0;for(int n=1;n<=66;n++){total+=cnt[n];attain+=hits[n];}
    printf("ALL %lld ATTAIN %lld EXCESS %lld\n",total,attain,excess);
}
''')
exe = work/"scan"
cc = shutil.which("c++") or shutil.which("g++")
subprocess.run([cc,"-std=c++17","-O3","-march=native",str(src),"-o",str(exe)],check=True)
print("Build directory:", work, flush=True)
M = 5**60
def df(d):
    return prod(range(1,2*d+2,2))
baseC = 24**5 * factorial(5) * prod(df(d) for d in (2,2,4,8))
r5, rem = divmod(27629*baseC,33177600)
assert not rem
known = {12:(M,r5), 63:(5**57,3550584124054408935889127234649658203125),
         66:(M,666540632343689430336156162799072265625000)}
with subprocess.Popen([str(exe)],stdout=subprocess.PIPE,text=True) as proc:
    for line in proc.stdout:
        print(line,end="",flush=True)
        if line.startswith("CHECK "):
            _,w,*ds=line.split()
            mod,ref=known[int(w)]
            actual=sum(int(x)*5**(12*i) for i,x in enumerate(ds))
            assert (actual-ref)%mod==0,(w,actual,ref)
    assert proc.wait()==0
```

