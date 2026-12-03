```python
import itertools as it
import math
import os
import shutil
import subprocess
import tempfile
import numpy as np
import networkx as nx

# Exhaust the minimum-support stratum without prescribing the occupied cells.
# A total-81 matrix has at least 12 occupied cells. On any 12-cell support
# it is 7*S minus three unit deficits, repetitions of deficit cells allowed.
A = np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
B = np.array([[(m >> j) & 1 for j in range(5)] for m in range(32)])
def comp(n,d):
    if d == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for z in comp(n-i,d-1):
                yield (i,)+z

def margins(q):
    v = []
    for t in range(q):
        b = np.array([(-t)%q,t,t,t,(-2*t)%q])
        for z in comp((6*q-int(b.sum()))//q,5):
            v.append(b+q*np.array(z))
    v = np.array(v)
    assert np.all(v.sum(1)==6*q) and not np.any((v@A)%q)
    assert len(set(map(tuple,v)))==len(v)
    return v

v = margins(8)
assert len(v)==595 and np.all(v[:210]%8==0)
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;
using P=array<int,5>;
using U=uint64_t;
using LL=long long;
constexpr int N=595,K=10;
P V[N],perm[120],lab[20];
int sub[N][32],colmap[120][32],nr=0;
U ok[32][49][K];
unsigned compat[N][20];
vector<pair<P,int>> shapes;
P s;
LL completed=0, ntotal=0, nfree=0, norient=0, norient_free=0, lookups=0;
auto beginT=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-beginT).count();}
void support(int n,int lo,int rem){
    if(n==5){
        if(rem)return;
        // Stabilizer includes equal-row permutations, not only column permutations.
        int colaut=0;
        for(int p=0;p<120;p++){
            P t;
            for(int i=0;i<5;i++)t[i]=colmap[p][s[i]];
            sort(t.begin(),t.end());
            if(t<s)return;
            colaut+=(t==s);
        }
        int a=colaut;
        for(int i=0;i<5;){
            int j=i+1;while(j<5&&s[j]==s[i])j++;
            for(int x=2;x<=j-i;x++)a*=x;
            i=j;
        }
        if(!a || 14400%a)abort();
        shapes.push_back({s,a});
        return;
    }
    for(int m=lo;m<32;m++){
        int r=rem-__builtin_popcount((unsigned)m);
        if(0<=r&&r<=5*(4-n)){s[n]=m;support(n+1,m,r);}
    }
}
// Return an actual feasible pair. In t0 mode all margins are multiples of 8,
// so these certificates are invariant under arbitrary row/column relabelling.
bool findpair(const int h[5][5],bool t0,int &ri,int &ci){
    int a[5][32]={},ct[5]={};
    for(int i=0;i<5;i++){
        for(int j=0;j<5;j++)ct[j]+=h[i][j];
        for(int m=1;m<32;m++)
            a[i][m]=a[i][m&(m-1)]+h[i][__builtin_ctz((unsigned)m)];
    }
    const int nw=t0?4:K;
    U rows[K],cols[K];
    for(int k=0;k<nw;k++){
        rows[k]=cols[k]=~U(0);
        for(int i=0;i<5;i++){
            rows[k]&=ok[1<<i][a[i][31]][k];
            cols[k]&=ok[1<<i][ct[i]][k];
        }
    }
    if(t0)rows[3]&=(U(1)<<18)-1,cols[3]&=(U(1)<<18)-1;
    U cn=0;for(int k=0;k<nw;k++)cn|=cols[k];
    if(!cn)return false;
    for(int k=0;k<nw;k++)for(U x=rows[k];x;x&=x-1){
        int i=64*k+__builtin_ctzll(x);
        U f[K];memcpy(f,cols,nw*sizeof(U));
        bool live=true;
        for(int m=1;live&&m<31;m++){
            int t=0;for(int u=0;u<5;u++)t+=min(V[i][u],a[u][m]);
            if(t==48)continue;
            U any=0;for(int j=0;j<nw;j++)any|=(f[j]&=ok[m][t][j]);
            live=bool(any);
        }
        if(live)for(int j=0;j<nw;j++)if(f[j]){
            ri=i;ci=64*j+__builtin_ctzll(f[j]);return true;
        }
    }
    return false;
}
int main(){
    for(int i=0;i<N;i++){
        for(int &x:V[i])if(!(cin>>x))return 2;
        for(int m=0;m<32;m++){
            int t=0;for(int j=0;j<5;j++)if(m>>j&1)t+=V[i][j];
            sub[i][m]=t;
            for(int u=t;u<=48;u++)ok[m][u][i/64]|=U(1)<<(i%64);
        }
    }
    P p={0,1,2,3,4};int nl=0;
    do{
        perm[nr]=p;
        for(int m=0;m<32;m++)for(int j=0;j<5;j++)
            if(m>>p[j]&1)colmap[nr][m]|=1<<j;
        nr++;
        if(p[1]<p[2]&&p[2]<p[3])lab[nl++]=p;
    }while(next_permutation(p.begin(),p.end()));
    if(nr!=120||nl!=20)abort();
    // lab[a][i] is the original vertex assigned label i. compat gives all
    // assignments preserving the validity of this same *physical* margin.
    for(int i=0;i<N;i++)for(int a=0;a<20;a++){
        P raw;for(int k=0;k<5;k++)raw[lab[a][k]]=V[i][k];
        unsigned z=0;
        for(int b=0;b<20;b++){
            const P &p=lab[b];int t=raw[p[1]]%8;
            if((raw[p[0]]+t)%8==0&&raw[p[2]]%8==t&&
               raw[p[3]]%8==t&&(raw[p[4]]+2*t)%8==0)z|=1u<<b;
        }
        if(!(z>>a&1))abort();
        compat[i][a]=z;
    }
    support(0,0,12);
    LL ns=0;for(auto &u:shapes)ns+=14400/u.second;
    if(ns!=5200300)abort();
    printf("support orbits under independent S5 labellings %zu; labelled supports %lld\n",shapes.size(),ns);
    fflush(stdout);
    int h[5][5],hp[5][5];
    for(auto &sh:shapes){
        const P &s=sh.first;int aut=sh.second;
        vector<pair<int,int>> cells;
        for(int i=0;i<5;i++)for(int j=0;j<5;j++)
            if((h[i][j]=7*((s[i]>>j)&1)))cells.push_back({i,j});
        int *e[12];for(int c=0;c<12;c++)e[c]=&h[cells[c].first][cells[c].second];
        for(int u=0;u<12;u++)for(int w=u;w<12;w++)for(int d=w;d<12;d++){
            --*e[u];--*e[w];--*e[d];
            int i=-1,j=-1;
            norient++;
            ntotal+=14400/aut;
            if(!findpair(h,true,i,j)){
                nfree+=14400/aut;norient_free++;
                unsigned missing[20];for(auto &x:missing)x=(1u<<20)-1;
                for(int a=0;a<20;a++)while(missing[a]){
                    int b=__builtin_ctz(missing[a]);lookups++;
                    for(int y=0;y<5;y++)for(int z=0;z<5;z++)
                        hp[y][z]=h[lab[a][y]][lab[b][z]];
                    if(!findpair(hp,false,i,j)){
                        printf("AVOID");
                        for(int y=0;y<5;y++)for(int z=0;z<5;z++)printf(" %d",hp[y][z]);
                        puts("");fflush(stdout);return 0;
                    }
                    unsigned rr=compat[i][a],cc=compat[j][b];
                    while(rr){missing[__builtin_ctz(rr)]&=~cc;rr&=rr-1;}
                }
            }
            ++*e[u];++*e[w];++*e[d];
        }
        completed++;
        if(completed%100==0||sec()>241){
            printf("completed %lld/%zu supports; labelled caps %lld, no t0 pair %lld, full lookups %lld, seconds %.2f\n",
                   completed,shapes.size(),ntotal,nfree,lookups,sec());fflush(stdout);
            if(sec()>241)break;
        }
    }
    printf("final completed %lld/%zu; labelled caps %lld; labelled t0-free %lld; representative placements %lld, t0-free %lld; full lookups %lld\n",
           completed,shapes.size(),ntotal,nfree,norient,norient_free,lookups);
    return 0;
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as tmp:
    path = os.path.join(tmp,"exhaust")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    p = subprocess.run([path],input="\n".join(" ".join(map(str,r)) for r in v),
                       capture_output=True,text=True,check=True,timeout=255)
print(p.stdout,flush=True)
lines = [line for line in p.stdout.splitlines() if line.startswith("AVOID ")]
if lines:
    h = np.array(list(map(int,lines[0].split()[1:]))).reshape(5,5)
    assert h.sum()==81 and np.all((0<=h)&(h<=7))
    def check(H,q):
        r=margins(q)
        sub=r@B.T
        cand=np.flatnonzero(np.all(r<=H.sum(0),axis=1))
        n=0
        first=None
        for i in np.flatnonzero(np.all(r<=H.sum(1),axis=1)):
            bound=np.minimum(r[i,:,None],H@B.T).sum(0)
            js=cand[np.all(sub[cand]<=bound,axis=1)]
            n+=len(js)
            if first is None and len(js):
                first=(r[i],r[js[0]])
        if first is None:
            return n,None
        R,C=first
        g=nx.DiGraph()
        for i in range(5):
            g.add_edge(10,i,capacity=int(R[i]))
            g.add_edge(5+i,11,capacity=int(C[i]))
            for j in range(5):
                g.add_edge(i,5+j,capacity=int(H[i,j]))
        f,flow=nx.maximum_flow(g,10,11)
        x=np.array([[flow[i][5+j] for j in range(5)] for i in range(5)])
        assert f==x.sum()==6*q and np.all((0<=x)&(x<=H))
        assert not np.any((x.sum(0)@A)%q) and not np.any((x.sum(1)@A)%q)
        return n,(x.tolist(),math.prod(math.comb(int(a),int(b)) for a,b in zip(H.flat,x.flat)))
    assert check(h,8)==(0,None)
    for k in range(25):
        M=2*h+1
        M.flat[k]-=1
        assert M.sum()==186
        n,x=check(M,16)
        print("omit",divmod(k,5),"feasible pairs",n,
              "profile and indexed contribution" if n else "exact N96",x if n else 0)
```
