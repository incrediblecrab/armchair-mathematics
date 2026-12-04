```python
import os, shutil, subprocess, tempfile

# Minimum number of vertices beyond a marked seed needed for ONE hole
# avoiding both guards, in the component containing 2,3,4 and the P5.
# Treat the two seeds not touching 2,3,4 separately.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <tuple>
using namespace std;
using U=unsigned;
U a[20]={};
int p[5],w[5];
int idx(U z){return __builtin_ctz(z);}
U bit(int v){return 1u<<v;}
int pc(U z){return __builtin_popcount(z);}
void add(int v,U nb){
    a[v]=nb;for(;nb;nb&=nb-1)a[idx(nb)]|=bit(v);
}
void del(int v){
    for(U z=a[v];z;z&=z-1)a[idx(z)]^=bit(v);
    a[v]=0;
}
int paths(int s,U left,int len,bool first){
    if(len==6)return 1;
    int count=0;
    for(U z=left&a[s];z;z&=z-1){
        count+=paths(idx(z),left&~a[s],len+1,first);
        if(first&&count)return 1;
    }
    return count;
}
int p6(int n,bool first=true){
    U full=bit(n)-1;int count=0;
    for(int s=0;s<n;s++){
        count+=paths(s,full^bit(s),1,first);
        if(first&&count)return 1;
    }
    return count/2;
}
U ball(int s,U allowed,int nsteps){
    U seen=bit(s);
    for(int j=0;j<nsteps;j++){
        U ext=seen;
        for(U z=seen;z;z&=z-1)ext|=a[idx(z)]&allowed;
        seen=ext;
    }
    return seen;
}
int flip(int t){
    if(t>=32)return 38-(t-32);
    int h=0;for(int i=0;i<5;i++)if(t&bit(i))h|=bit(4-i);
    return h;
}
bool canonical(){
    for(int f=0;f<2;f++)for(int rev=0;rev<2;rev++){
        for(int i=0;i<5;i++){
            int t=w[rev?4-i:i];if(f)t=flip(t);
            if(t<w[i])return false;
            if(t>w[i])break;
        }
    }
    return true;
}
map<tuple<int,int,int>,long long> counts;
map<pair<int,int>,array<int,7>> samples;
int apart=0;
void check(int n){
    if(!canonical())return;
    U full=bit(n)-1,R=full&~(a[0]|1u);
    if(ball(p[0],R,4)!=R){apart++;return;}
    int m=p[2],o=0;
    for(int v:p)o+=v<6;
    U S=R&~(a[m]|bit(m)|a[3]|8u);
    assert(!(S&~(bit(p[0])|bit(p[4]))));
    assert(pc(S)<=2 && (pc(S)!=2 || !(a[idx(S)]&(S&(S-1)))));
    // For a two-vertex extension, two old opposite vertices and two
    // new opposite vertices must form the C4. One legal neighborhood
    // suffices: the other new vertex can be its false twin.
    // With no old safe vertex, a four-vertex extension must use a new
    // C4; at least one of its vertices has an old neighbor in R.
    int ns=pc(S),cost=3;
    U xmask=0;
    if(ns!=1){
        U avail=full&~(1u|8u|bit(m));
        U req=ns==2?S:0u,free=avail&~req;
        cost=ns==2?3:5;
        for(U z=free;;z=(z-1)&free){
            U x=z|req;
            if(x&R){
                add(n,x);bool ok=!p6(n+1);del(n);
                if(ok){cost=ns==2?2:4;xmask=x;break;}
            }
            if(!z)break;
        }
    }
    counts[{o,ns,cost}]++;
    auto key=make_pair(ns,cost);
    if(samples.count(key))return;
    // Materialize the upper-bound construction and independently count
    // paths and verify the four-step membership certificate.
    int q=n;U hole=0;
    if(cost==2){
        add(q++,xmask);add(q++,xmask);hole=S|bit(n)|bit(n+1);
    }else{
        int u;
        if(cost==3)u=idx(S);
        else if(cost==4){u=q;add(q++,xmask);}
        else{
            // A connector complete to all old vertices except 0, then
            // x with neighbors 1,5 and connector. x acts like 0 on the
            // old graph; the connector misses just 0.
            int c=q;add(q++,full^1u);u=q;add(q++,34u|bit(c));
        }
        // Substitute a C4 for u, retaining u as its first vertex.
        U nb=a[u];int v=q;add(q++,nb|bit(u));
        int y=q;add(q++,nb|bit(v));int z=q;add(q++,nb|bit(y)|bit(u));
        hole=bit(u)|bit(v)|bit(y)|bit(z);
    }
    assert(q==n+cost && pc(hole)==4);
    U K=(bit(q)-1)&~(1u|a[0]);
    assert(!(hole&(a[m]|bit(m)|a[3]|8u)));
    for(U z=hole;z;z&=z-1)assert(pc(a[idx(z)]&hole)==2);
    for(U z=K;z;z&=z-1)assert(ball(idx(z),K,4)==K);
    int nbads=p6(q,false);assert(nbads==0);
    samples[key]={w[0],w[1],w[2],w[3],w[4],(int)xmask,nbads};
    while(q>n)del(--q);
}
void dfs(int d,int n){
    if(d==5){check(n);return;}
    for(int t=0;t<=36;t++){
        if(t==32||t==33)continue;
        int v=t<32?n:t-32;U nb=t<32?U(t<<1):a[v];
        if(t<32&&d&&p[d-1]>=6)nb|=bit(p[d-1]);
        bool ok=true;
        for(int i=0;i<d;i++)if(v==p[i]||bool(nb&bit(p[i]))!=(i==d-1))ok=false;
        if(!ok)continue;
        p[d]=v;w[d]=t;
        if(t>=32)dfs(d+1,n);
        else{add(v,nb);if(!p6(n+1))dfs(d+1,n+1);del(v);}
    }
}
int main(){
    for(int i=0;i<6;i++)a[i]=bit((i+1)%6)|bit((i+5)%6);
    dfs(0,6);
    puts("P5/C6 overlap, old vertices safe from both, minimum additions for shared hole, seed orbits");
    map<int,long long> totals;
    for(auto [k,v]:counts){auto [o,s,c]=k;
        printf("%d %d %d %lld\n",o,s,c,v);totals[c]+=v;}
    printf("non-touching seed orbits excluded: %d\n",apart);
    for(auto [c,v]:totals)printf("cost %d total %lld\n",c,v);
    for(auto [k,e]:samples){printf("sample safe=%d cost=%d: ",k.first,k.second);
        for(int t:e)printf("%d ",t);puts("");}
}
"""
with tempfile.TemporaryDirectory() as d:
    exe = os.path.join(d, "common")
    cc = shutil.which("c++") or shutil.which("g++")
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    subprocess.run([exe], check=True, timeout=275)
```
