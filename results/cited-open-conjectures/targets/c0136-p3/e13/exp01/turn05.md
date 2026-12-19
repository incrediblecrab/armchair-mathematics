```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint64_t;
using V=uint32_t;
using A=vector<int>;
using Big=array<U,3>;
constexpr int W=69;
constexpr U B=95367431640625ULL; // 5^20
constexpr V Q=244140625;         // 5^12
const Big zero{},one{1,0,0},missing{UINT64_MAX,0,0};
U p5[21];
V binom[72][72];
int off[W+1][W+2],vp[W+3],slots;
vector<int> base;
vector<Big> raw;
vector<V> mom,con;
A tuple_;
long long nt[70],at[70],bad[70];
auto start=chrono::steady_clock::now();
double wall(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
void layout(int rem,int cap){
    int s=W-rem;
    base.push_back(slots-(s+2)/3);
    slots+=W/3-(s+2)/3+1;
    for(int x=2;x<=min(rem,cap);x++)layout(rem-x,x);
}
int idx(const A& a,int w){
    int r=0,rem=W;
    for(int d:a){
        if(d<=2)break;
        int x=d-1;
        r+=off[rem][x];rem-=x;
    }
    return base[r]+w/3;
}
void acc(Big &z,const Big &b,int k){
    for(int i=0;i<3;i++)z[i]+=b[i]*k;
}
Big reduce(Big z){
    for(int i=0;i<2;i++){z[i+1]+=z[i]/B;z[i]%=B;}
    z[2]%=B;
    return z;
}
// Disconnected labelled moment times 2^(4w/3+3n) prod (2d+1)!!.
// The normalization is multiplicative across disconnected components.
Big moment(A a,int w){
    if(a.empty()){assert(w==0);return one;}
    sort(a.begin(),a.end(),greater<int>());
    const int d=a.back();
    int id=-1;
    if(d>=2){
        id=idx(a,w);
        if(raw[id][0]!=UINT64_MAX)return raw[id];
    }
    a.pop_back();
    Big z{};
    if(d==1){
        int sum=0;for(int x:a)sum+=2*x+1;
        acc(z,moment(a,w),8*sum+1);
        return reduce(z);
    }
    for(int i=0,j;i<(int)a.size();i=j){
        int x=a[i];
        for(j=i+1;j<(int)a.size()&&a[j]==x;j++);
        if(d+x==0)continue;
        a[i]=d+x-1;
        acc(z,moment(a,w),8*(j-i)*(2*x+1));
        a[i]=x;
    }
    if(d==0){
        int t=count(a.begin(),a.end(),0);
        if(t>=2){
            a.resize(a.size()-2);
            acc(z,moment(a,w+3),16*t*(t-1));
        }
        return reduce(z);
    }
    for(int b=0;b<=d-2-b;b++){
        a.push_back(b);a.push_back(d-2-b);
        acc(z,moment(a,w-3),1+(b!=d-2-b));
        a.pop_back();a.pop_back();
    }
    return raw[id]=reduce(z);
}
// Divide by 5^h, retaining 12 digits. Since u <= w, h <= 46,
// so 60 source digits suffice. All divisions by 5 are checked.
V rescale(Big z,int h){
    if(h<0)return -h>=12?0:V((z[0]%Q)*p5[-h]%Q);
    int j=h/20,r=h%20;
    assert(j<3 && h+12<=60);
    for(int i=0;i<j;i++)assert(z[i]==0);
    assert(z[j]%p5[r]==0);
    U y=z[j]/p5[r];
    if(j+1<3 && 20-r<12)y+=(z[j+1]%Q)*p5[20-r];
    return y%Q;
}
struct Group{int x,n;};
struct Split{
    int w,gc=0,ones;
    Group gr[14];
    // Sum a layer at a time; each reduced summand is < Q and
    // there are at most 70 branches, so no overflow occurs.
    V rec(int i,int sl,int sr,int rl,int rr){
        if(i==gc){
            int j=(3-sl%3)%3;
            U ans=0;
            for(;j<=ones;j+=3){
                int wl=sl+j,wr=sr+ones-j;
                if(!wr)continue;
                V f=con[base[rl]+wl/3],m=mom[base[rr]+wr/3];
                if(!f||!m)continue;
                U t=U(f)*m%Q;
                ans+=(j&&j!=ones)?t*binom[ones][j]%Q:t;
            }
            return ans%Q;
        }
        auto [x,n]=gr[i];
        int right[35],r=rr;
        right[0]=r;
        for(int k=0;k<n;k++){r+=off[W-sr-k*x][x];right[k+1]=r;}
        U ans=0;
        for(int j=0;j<=n;j++){
            U t=rec(i+1,sl+j*x,sr+(n-j)*x,rl,right[n-j]);
            ans+=(j&&j!=n)?t*binom[n][j]%Q:t;
            if(j<n)rl+=off[W-sl-j*x][x];
        }
        return ans%Q;
    }
    V calc(const A& a,int weight){
        w=weight;
        int x=a[0]-1,i=1;
        while(i<(int)a.size() && a[i]>2){
            int j=i+1;while(j<(int)a.size() && a[j]==a[i])j++;
            gr[gc++]={a[i]-1,j-i};i=j;
        }
        ones=int(a.size())-i;
        return rec(0,x,0,x==1?0:off[W][x],0);
    }
};
void process(int phase,int w){
    int n=tuple_.size();
    if(w==W && n%5!=3)return;
    int id=idx(tuple_,w);
    if(phase==0){
        int u=0;for(int d:tuple_)u+=vp[d];
        mom[id]=rescale(moment(tuple_,w),u-w/3);
        return;
    }
    Split s;
    V f=(Q+mom[id]-s.calc(tuple_,w))%Q;
    con[id]=f;
    if(w!=W)return;
    nt[n]++;
    if(f%p5[11]){
        if(bad[n]++==0){
            printf("EXCESS scaled residue %u mod %u tuple:",f,Q);
            for(int d:tuple_)printf(" %d",d);
            puts("");fflush(stdout);
        }
    }else if(f)at[n]++;
    if(n==13 && tuple_[0]==58 && tuple_[1]==2){
        printf("witness rescaled connected residue %u mod %u\n",f,Q);
        fflush(stdout);
    }
}
void gen(int rem,int cap,int w,int phase){
    if(!rem){process(phase,w);return;}
    for(int x=min(cap,rem);x>=1;x--){
        tuple_.push_back(x+1);gen(rem-x,x,w,phase);tuple_.pop_back();
    }
}
int main(){
    p5[0]=1;for(int i=1;i<=20;i++)p5[i]=5*p5[i-1];
    assert(B==p5[20] && Q==p5[12]);
    for(int i=0;i<72;i++){
        binom[i][0]=binom[i][i]=1;
        for(int j=1;j<i;j++)binom[i][j]=(binom[i-1][j]+binom[i-1][j-1])%Q;
    }
    for(int d=1;d<W+3;d++){
        vp[d]=vp[d-1];int t=2*d+1;
        while(t%5==0){vp[d]++;t/=5;}
        assert(d==1 || vp[d]<=d-1);
    }
    for(int r=0;r<=W;r++){
        off[r][2]=1;
        for(int x=2;x<=W;x++)
            off[r][x+1]=off[r][x]+(r>=x?off[r-x][x+1]:0);
    }
    layout(W,W);
    assert(base.size()==size_t(off[W][W+1]));
    raw.assign(slots,missing);mom.resize(slots);
    for(int phase=0;phase<=1;phase++){
        if(phase==1){
            vector<Big>().swap(raw);
            con.resize(slots);
        }
        for(int w=3;w<=W;w+=3){
            gen(w,w,w,phase);
            if(w>=42 || w%15==0){
                printf("phase %d weight %d wall %.1f\n",phase,w,wall());
                fflush(stdout);
            }
        }
    }
    long long total=0,attain=0,excess=0;
    for(int n=3;n<=69;n+=5){
        printf("n %d tested %lld attained %lld excess %lld\n",n,nt[n],at[n],bad[n]);
        total+=nt[n];attain+=at[n];excess+=bad[n];
    }
    assert(total==711184);
    printf("TOTAL %lld ATTAINED %lld EXCESS %lld\n",total,attain,excess);
}
'''
with tempfile.TemporaryDirectory(prefix="lx24_") as tmp:
    path=Path(tmp)
    (path/"scan.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(path/"scan.cpp"),"-o",str(path/"scan")],check=True)
    try:
        run=subprocess.run([str(path/"scan")],timeout=282)
        print("worker exit",run.returncode,flush=True)
    except subprocess.TimeoutExpired:
        print("Worker reached this run's time limit; only completed phases count.",flush=True)
```
