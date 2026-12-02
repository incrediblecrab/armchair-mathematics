```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which
import sys

src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>
using namespace std;
using Z = mpz_class;
using U = unsigned long;
constexpr int W=60;
int P[61][61], delta[61][61][61];
U C[61][61];
Z df[64], fac[22], base, one=1, primes[2]={5,7};
int bval[2][64], pred[2]={10,7}, baseval[2];
int mx[2]={-1,-1}, hist[2][64];
long long visited=0;
bool excess=false;
auto start=chrono::steady_clock::now();

struct Key {
    int rank=0, used=0, ones=0, n=0;
    void add(int x,int k=1) {
        if(!k || x<=0) return;
        if(x==1) ones+=k;
        else {rank+=delta[x][used][k]; used+=x*k;}
        n+=k;
    }
};
struct Group {int x,m;};
Group gr[64],rest[64]; int ng,nr;
vector<int> off;
vector<uint32_t> loc;
vector<uint8_t> sizeN;
constexpr uint32_t SHIFT=18, BLOCK=1u<<SHIFT;
vector<unique_ptr<mp_limb_t[]>> pool;
uint32_t tail=0;

void save(Key k,const Z& z) {
    int id=off[k.rank]+k.ones;
    size_t s=mpz_size(z.get_mpz_t());
    if(!s || s>255 || sizeN[id]) throw runtime_error("invalid/duplicate DVV state");
    if((tail&(BLOCK-1))+s>BLOCK) tail=(tail+BLOCK-1)&~(BLOCK-1);
    if((tail>>SHIFT)==pool.size()) pool.emplace_back(new mp_limb_t[BLOCK]);
    memcpy(pool[tail>>SHIFT].get()+(tail&(BLOCK-1)),mpz_limbs_read(z.get_mpz_t()),s*sizeof(mp_limb_t));
    loc[id]=tail; sizeN[id]=s; tail+=s;
}
struct Item {__mpz_struct z; U mul;};
Item get(Key k,int onesInserted=0) {
    Item it; it.mul=1;
    if(k.n==0) {
        if(onesInserted!=1 && onesInserted!=2) throw runtime_error("unstable lookup");
        it.z=*one.get_mpz_t(); it.mul=onesInserted==1?3:9;
        return it;
    }
    int id=off[k.rank]+k.ones;
    uint32_t q=loc[id]; int s=sizeN[id];
    if(!s) throw runtime_error("DVV dependency missing");
    mpz_roinit_n(&it.z,pool[q>>SHIFT].get()+(q&(BLOCK-1)),s);
    if(onesInserted) {
        int w=k.used+k.ones;
        int f=2*(w/3)+k.n+w%3;
        for(int i=0;i<onesInserted;++i) it.mul*=3*(f+i);
    }
    return it;
}
template<class F> void partitions(int w,F f) {
    int a[62],last=0; a[0]=w;
    while(true) {
        Key k; ng=0;
        for(int i=0;i<=last;) {
            int j=i+1; while(j<=last && a[j]==a[i]) ++j;
            gr[ng++]={a[i],j-i}; k.add(a[i],j-i); i=j;
        }
        f(k);
        if(excess) return;
        int left=0;
        while(last>=0 && a[last]==1) {++left; --last;}
        if(last<0) return;
        --a[last]; ++left;
        while(left>a[last]) {left-=a[last]; a[last+1]=a[last]; ++last;}
        a[++last]=left;
    }
}
// Remove one copy from group i (and optionally j); insert a part y.
Key change(int i,int j,int y) {
    Key k;
    for(int h=0;h<ng;++h) {
        if(y>=gr[h].x) {k.add(y); y=0;}
        k.add(gr[h].x,gr[h].m-(h==i)-(h==j));
    }
    k.add(y); return k;
}
Z result, tmp, splits, bins[22], vtmp;
int splitWeight, rg, sg;
void sub(int h,Key l,Key r,U mult) {
    if(rg==sg && 2*(l.used+l.ones)>splitWeight) return;
    if(h<nr && rest[h].x!=1) {
        int x=rest[h].x,m=rest[h].m;
        for(int a=0;a<=m;++a) {
            Key ll=l,rr=r; ll.add(x,a); rr.add(x,m-a);
            sub(h+1,ll,rr,mult*C[m][a]);
        }
        return;
    }
    int m=h<nr?rest[h].m:0, hi=m;
    if(rg==sg) hi=min(hi,splitWeight/2-l.used);
    int lo=(3-(l.used+rg+2)%3)%3;
    for(int a=lo;a<=hi;a+=3) {
        Key ll=l,rr=r; ll.add(1,a); rr.add(1,m-a);
        int wl=ll.used+ll.ones, j=(wl+rg+2)/3;
        ll.add(rg-1); rr.add(sg-1);
        Item L=get(ll,rg==1), R=get(rr,sg==1);
        U factor=mult*C[m][a]*L.mul*R.mul;
        if(rg!=sg || 2*wl!=splitWeight) factor*=2;
        mpz_mul(tmp.get_mpz_t(),&L.z,&R.z);
        mpz_addmul_ui(bins[j].get_mpz_t(),tmp.get_mpz_t(),factor);
    }
}
U valuation(const Z& z,int i) {
    return mpz_remove(vtmp.get_mpz_t(),z.get_mpz_t(),primes[i].get_mpz_t());
}
void printval(const char *tag,int p,int e,const Z& z) {
    Z b=base;
    cout<<tag<<" p="<<p<<" exponent="<<e<<" tuple=";
    for(int i=ng-1;i>=0;--i) {
        int d=gr[i].x+1;
        cout<<d<<"^"<<gr[i].m<<" ";
        for(int c=0;c<gr[i].m;++c) b*=df[d];
    }
    mpq_class q(z,b); q.canonicalize();
    cout<<"I="<<q<<endl;
}
void state(int w,Key k) {
    int g=w/3+1;
    result=0;
    if(w%3) {
        for(int i=0;i<ng;++i) {
            int x=gr[i].x;
            Item v=get(change(i,-1,x-1),x==1);
            mpz_addmul_ui(result.get_mpz_t(),&v.z,U(gr[i].m)*(2*x+3)*v.mul);
        }
    } else if(k.n==1) result=df[w+1];
    else {
        int last=ng-1,x=gr[last].x,d=x+1;
        nr=0;
        for(int i=0;i<ng;++i) {
            int v=gr[i].x,m=gr[i].m-(i==last);
            if(!m) continue;
            rest[nr++]={v,m};
            Item z=get(change(i,last,v+x));
            mpz_addmul_ui(result.get_mpz_t(),&z.z,U(m)*(2*v+3));
        }
        Key rem=change(last,-1,0);
        splitWeight=w-x;
        for(int j=0;j<=g;++j) bins[j]=0;
        for(rg=0;2*rg<=d-2;++rg) {
            sg=d-2-rg;
            Key a=rem; a.add(sg-1); a.add(rg-1);
            Item z=get(a,(rg==1)+(sg==1));
            mpz_addmul_ui(result.get_mpz_t(),&z.z,12UL*g*(rg==sg?1:2)*z.mul);
            sub(0,Key{},Key{},1);
        }
        splits=0;
        for(int j=0;j<=g;++j)
            mpz_addmul_ui(splits.get_mpz_t(),bins[j].get_mpz_t(),C[g][j]);
        if(mpz_odd_p(splits.get_mpz_t())) throw runtime_error("nonintegral half-split");
        mpz_fdiv_q_2exp(splits.get_mpz_t(),splits.get_mpz_t(),1); result+=splits;
    }
    save(k,result);
    if(w!=60) return;
    ++visited;
    for(int i=0;i<2;++i) {
        int b=baseval[i];
        for(int h=0;h<ng;++h) b+=gr[h].m*bval[i][gr[h].x+1];
        int e=max(0,b-int(valuation(result,i)));
        if(e>pred[i]) {
            printval("EXCESS",i?7:5,e,result); excess=true; return;
        }
        ++hist[i][e];
        if(e>mx[i]) {
            mx[i]=e;
            if(e==pred[i]) printval("WITNESS",i?7:5,e,result);
        }
        if(ng==2 && gr[0].m==1 &&
           ((i==0 && gr[0].x==50 && gr[1].x==1 && gr[1].m==10) ||
            (i==1 && gr[0].x==46 && gr[1].x==2 && gr[1].m==7)))
            printval("CROSSCHECK",i?7:5,e,result);
    }
}
int main() {
    static_assert(sizeof(U)>=8);
    for(int n=0;n<=60;++n) {
        C[n][0]=C[n][n]=1;
        for(int j=1;j<n;++j) C[n][j]=C[n-1][j-1]+C[n-1][j];
    }
    P[0][0]=1;
    for(int x=1;x<=60;++x) for(int w=0;w<=60;++w)
        P[x][w]=P[x-1][w]+(w<x?0:P[x][w-x]);
    for(int x=2;x<=60;++x) for(int u=0;u<=60;++u)
        for(int m=1;u+m*x<=60;++m)
            delta[x][u][m]=delta[x][u][m-1]+P[x-1][60-u-(m-1)*x];
    df[0]=1; fac[0]=1;
    for(int d=1;d<64;++d) df[d]=df[d-1]*(2*d+1);
    for(int g=1;g<=21;++g) fac[g]=fac[g-1]*g;
    mpz_ui_pow_ui(base.get_mpz_t(),24,21); base*=fac[21];
    for(int i=0;i<2;++i) {
        baseval[i]=valuation(base,i);
        for(int d=0;d<64;++d) bval[i][d]=valuation(df[d],i);
    }
    off.assign(P[60][60],-1); int count=0;
    partitions(60,[&](Key k){
        if(off.at(k.rank)!=-1) throw runtime_error("rank collision");
        off[k.rank]=count; count+=k.ones+1;
    });
    loc.resize(count); sizeN.resize(count);
    cout<<"indexed states (including empty)="<<count<<endl;
    for(int w=1;w<=60 && !excess;++w) {
        partitions(w,[&](Key k){state(w,k);});
        if(w%6==0)
            cout<<"weight="<<w<<" time="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()
                <<"s packed_MiB="<<(uint64_t(tail)*sizeof(mp_limb_t)>>20)<<endl;
    }
    if(!excess) {
        if(visited!=966467) throw runtime_error("incomplete coverage");
        cout<<"COMPLETE tuples="<<visited<<endl;
        for(int i=0;i<2;++i) {
            cout<<"p="<<(i?7:5)<<" maximum="<<mx[i]<<" counts from exponent 0:";
            for(int j=0;j<=mx[i];++j) cout<<" "<<hist[i][j];
            cout<<endl;
        }
    }
}
'''
with TemporaryDirectory(dir=".") as t:
    wd=Path(t)
    (wd/"enumerate.cpp").write_text(src)
    run([which("g++"), "-std=c++17", "-O3", str(wd/"enumerate.cpp"),
         "-lgmpxx", "-lgmp", "-o", str(wd/"enumerate")],check=True)
    sys.stdout.flush()
    run([str((wd/"enumerate").resolve())],check=True)
```
