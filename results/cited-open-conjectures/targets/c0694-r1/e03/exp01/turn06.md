```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path

# Enumerate the FULL centralizer quotient. Test its pinned equations over
# finite fields, eliminating all dual constraints of support one or two to
# a fixed point. Unlike the defect cutoff this includes every odd orbit.
source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using A=array<int,16>;
struct Rot { A f; };
struct Tab { int best=-1,n=0,rot[8]; };
int k,nout,sc,par;
vector<Rot> R;
vector<Tab> tab;
A id,c,perm,gap;
U fac[17];
struct Tail { int mask,par; U z; };
vector<Tail> tails[12];
vector<U> keys[2],sizes[2];
unordered_map<U,int> oddid;
vector<int> ptr;
vector<unsigned> edges;
vector<long long> rhs;
int pinned=0,forbid=0;

void tailgen(int total,int rem,int cap,int mask,int cycles,U z,int last,int mult) {
    if(!rem){tails[total].push_back({mask,(total-cycles)&1,z});return;}
    for(int a=1;a<=min(rem,cap);a++){
        int m=a==last?mult+1:1;
        tailgen(total,rem-a,a,mask|(1<<(total-rem+a-1)),cycles+1,z*a*m,a,m);
    }
}
int permcode(const A& q) {
    int s=0; for(int i=0;i<k;i++) s|=q[i]<<(3*i);return s;
}
int rotgap(int v,int sh){
    if(!sh)return v;
    int w=0;const A &r=R[sh].f;
    for(int i=0;i<k;i++) w|=((v>>(4*i))&15)<<(4*r[i]);
    return w;
}
inline U keycode(int s,int d,int m){
    const Tab&t=tab[s]; int b=rotgap(d,t.rot[0]);
    for(int i=1;i<t.n;i++)b=min(b,rotgap(d,t.rot[i]));
    return (U(t.best)<<36)|(U(b)<<12)|m;
}
void emit(int i,int rem,int v) {
    if(i<k){
        for(int d=0;d<=rem;d++)emit(i+1,rem-d,v|(d<<(4*i)));
        return;
    }
    const Tab&t=tab[sc];
    int stab=0;
    for(int h=0;h<t.n;h++){
        int w=rotgap(v,t.rot[h]);if(w<v)return;stab+=(w==v);
    }
    assert(stab);
    for(const Tail &a:tails[rem]){
        int p=(par+nout-rem+a.par)&1;
        U key=(U(sc)<<36)|(U(v)<<12)|a.mask;
        keys[p].push_back(key);
        sizes[p].push_back(fac[nout]*R.size()/(stab*a.z));
        if(p)oddid.emplace(key,int(keys[p].size())-1);
    }
}
void init() {
    iota(id.begin(),id.end(),0); c=id;
    if(k==5){for(int i=0;i<5;i++)c[i]=(i+1)%5;}
    else {for(int i=0;i<4;i++)c[i]=(i+1)%4;c[4]=5;c[5]=4;}
    for(int a=0;a<(k==5?5:4);a++)for(int b=0;b<(k==5?1:2);b++){
        A r=id;int l=k==5?5:4;
        for(int i=0;i<l;i++)r[i]=(i+a)%l;
        if(k==6 && b)swap(r[4],r[5]);R.push_back({r});
    }
    nout=16-k;fac[0]=1;for(int i=1;i<=16;i++)fac[i]=fac[i-1]*i;
    for(int i=0;i<=nout;i++)tailgen(i,i,i,0,0,1,0,0);
    tab.resize(1<<(3*k));perm=id;
    do{
        int s=permcode(perm);Tab &t=tab[s];
        for(int h=0;h<int(R.size());h++){
            A q=id;const A&r=R[h].f;
            for(int i=0;i<k;i++)q[r[i]]=r[perm[i]];
            int w=permcode(q);
            if(t.best<0||w<t.best)t.best=w,t.n=0;
            if(w==t.best)t.rot[t.n++]=h;
        }
    }while(next_permutation(perm.begin(),perm.begin()+k));
    oddid.max_load_factor(0.75);oddid.reserve(k==5?148008:778870);
    do{
        sc=permcode(perm);if(tab[sc].best!=sc)continue;
        par=0;for(int i=0;i<k;i++)for(int j=0;j<i;j++)par^=(perm[j]>perm[i]);
        emit(0,nout,0);
    }while(next_permutation(perm.begin(),perm.begin()+k));
    for(int p=0;p<2;p++)assert(accumulate(sizes[p].begin(),sizes[p].end(),U(0))==fac[16]/2);
    assert(keys[1].size()==(k==5?148008:778870));
    assert(keys[0].size()==(k==5?148016:778870));
    rhs.assign(sizes[1].begin(),sizes[1].end());
}
A decode(U v) {
    A g=id;
    int free=k,s=v>>36,d=(v>>12)&0xffffff,m=v&4095;
    for(int i=0;i<k;i++){
        int a=i;for(int h=0;h<((d>>(4*i))&15);h++){g[a]=free;a=free++;}
        g[a]=(s>>(3*i))&7;
    }
    int last=0;
    while(m){
        int next=__builtin_ctz(m)+1, l=next-last;
        for(int i=0;i<l;i++)g[free+i]=free+(i+1)%l;
        free+=l;last=next;m&=m-1;
    }
    assert(free==16);return g;
}
inline U code(const A&g) {
    unsigned used=(1<<k)-1;int s=0,d=0;
    for(int i=0;i<k;i++){
        int j=g[i],h=0;while(j>=k){used|=1u<<j;j=g[j];h++;}
        s|=j<<(3*i);d|=h<<(4*i);
    }
    unsigned un=65535^used;int count[12]={};
    while(un){
        int i=__builtin_ctz(un),j=i,h=0;
        do{un^=1u<<j;j=g[j];h++;}while(j!=i);
        count[h]++;
    }
    int mask=0,off=0;
    for(int h=nout;h;h--)for(int a=0;a<count[h];a++){off+=h;mask|=1<<(off-1);}
    return keycode(s,d,mask);
}
void build(){
    edges.reserve(keys[0].size()*(k==5?43:48));ptr.push_back(0);
    for(int col=0;col<(int)keys[0].size();col++){
        A g=decode(keys[0][col]);int a=0,b=0;
        for(int i=0;i<16;i++){a+=g[i]!=i;b+=g[i]!=c[i];}
        bool pin=!a||!b;
        if(!pin && min(a,b)<5){forbid++;ptr.push_back(edges.size());continue;}
        pinned+=pin;
        array<int,120> hit;int h=0;
        for(int i=0;i<16;i++)for(int j=0;j<i;j++){
            swap(g[i],g[j]);auto it=oddid.find(code(g));assert(it!=oddid.end());
            hit[h++]=it->second;swap(g[i],g[j]);
        }
        sort(hit.begin(),hit.end());
        for(int j=0;j<120;){
            int end=j+1;while(end<120 && hit[j]==hit[end])end++;
            if(pin)rhs[hit[j]]-=end-j;
            else edges.push_back((unsigned(hit[j])<<7)|(end-j));
            j=end;
        }
        ptr.push_back(edges.size());
    }
    assert(pinned==2 && *min_element(rhs.begin(),rhs.end())>=0);
    printf("branch %d full odd/even %zu/%zu allowed column nonzeros %zu forbidden %d pins %d\n",
           k,keys[1].size(),keys[0].size(),edges.size(),forbid,pinned);fflush(stdout);
}
struct DSU{
    int p;vector<int>par,sz,wt;vector<char>dead;
    DSU(int n,int p):p(p),par(n),sz(n,1),wt(n,1),dead(n){iota(par.begin(),par.end(),0);}
    int find(int x){
        if(par[x]==x)return x;
        int a=par[x];par[x]=find(a);wt[x]=wt[x]*wt[a]%p;return par[x];
    }
    int inv(int x){for(int i=1;i<p;i++)if(i*x%p==1)return i;abort();}
    bool kill(int x){if(dead[x])return false;dead[x]=1;return true;}
    bool join(int x,int a,int y,int b){ // a*y_x+b*y_y=0
        if(sz[x]>sz[y])swap(x,y),swap(a,b);
        par[x]=y;wt[x]=(p-b)*inv(a)%p;sz[y]+=sz[x];return true;
    }
};
void screen(int p){
    int n=rhs.size();DSU d(n,p);
    vector<int> coeff(n),seen(n,-1),touch;
    for(int it=0;;it++){
        int changes=0,tag=0;fill(seen.begin(),seen.end(),-1);
        for(int col=0;col<int(keys[0].size());col++,tag++){
            if(ptr[col]==ptr[col+1])continue;
            touch.clear();
            for(int j=ptr[col];j<ptr[col+1];j++){
                unsigned e=edges[j];int a=(e&127)%p;if(!a)continue;
                int i=e>>7,r=d.find(i);if(d.dead[r])continue;
                if(seen[r]!=tag){seen[r]=tag;coeff[r]=0;touch.push_back(r);}
                coeff[r]+=a*d.wt[i];
            }
            int v[2],w[2],h=0;
            for(int r:touch)if(coeff[r]%p){
                if(h==2){h++;break;}
                v[h]=r;w[h++]=coeff[r]%p;
            }
            if(h==1)changes+=d.kill(v[0]);
            if(h==2)changes+=d.join(v[0],w[0],v[1],w[1]);
        }
        if(!changes)break;
    }
    vector<int> proj(n);int live=0;
    for(int i=0;i<n;i++){int r=d.find(i);if(!d.dead[r]){
        proj[r]=(proj[r]+(rhs[i]%p)*d.wt[i])%p;live++;
    }}
    int roots=0,bnz=0;
    for(int i=0;i<n;i++)if(d.par[i]==i&&!d.dead[i]){roots++;bnz+=(proj[i]!=0);}
    printf("p=%d live dual coordinates %d independent after weight<=2 elimination %d projected RHS support %d%s\n",
           p,live,roots,bnz,bnz?" (requires residual solve)":" (full system consistent modulo p)");
    fflush(stdout);
}
int main(int argc,char**argv){
    k=atoi(argv[1]);init();build();
    for(int p:{2,3,5,7,11})screen(p);
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("C++ accelerator unavailable; full screen not run")
else:
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="orbit-screen-",dir=".") as name:
        d=Path(name).resolve()
        (d/"screen.cpp").write_text(source)
        subprocess.run([compiler,"-O3","-std=c++17",str(d/"screen.cpp"),"-o",str(d/"screen")],check=True)
        for k in (5,6):
            try:
                subprocess.run([str(d/"screen"),str(k)],check=True,
                               timeout=max(1,282-(time.monotonic()-start)))
            except subprocess.TimeoutExpired:
                print("full screen time limit at branch",k,flush=True)
                break
```
