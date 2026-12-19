```python
import itertools, pathlib, shutil, subprocess, tempfile
import numpy as np

P = [(i,j) for i in range(8) for j in range(8-i)]
I = [u for u in P if min(*u,7-sum(u)) > 0]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
N = [{(i+a,j+b) for a,b in D if (i+a,j+b) in P} for i,j in P]
rows, edges = [], {}
for k,u in enumerate(P):
    for v in sorted(N[k]):
        if v <= u: continue
        uv = N[k] & N[P.index(v)]
        if len(uv) != 2: continue
        row = np.zeros(36,dtype=int)
        row[[k,P.index(v)]] = 1
        row[[P.index(y) for y in uv]] = -1
        edges[u,v] = len(rows)
        rows.append(row)
R = np.array(rows)
A = R[:,[P.index(u) for u in I]]
E = np.array([[edges[tuple(sorted(((i,j),(i+a,j+b))))] for a,b in D] for i,j in I])
for e in E:
    assert np.array_equal(R[e[0]]-R[e[3]],R[e[2]]-R[e[5]])
    assert np.array_equal(R[e[0]]-R[e[3]],R[e[4]]-R[e[1]])
# Certify bounds for exact enumeration of A x >= b with zero boundary.
rr = {tuple(q) for q in R}
rr2 = {tuple(q+t) for k,q in enumerate(R) for t in R[k+1:]}
for i,j in I:
    q = np.zeros(36,dtype=int)
    q[P.index((i,j))] = 2
    for v in [(i-1,j),(i+1,j)]: q[P.index(v)] -= 1
    assert tuple(q) in rr2
    q[:] = 0
    for v in [(i-1,j),(i,j-1)]: q[P.index(v)] += 1
    for v in [(i,j),(i-1,j-1)]: q[P.index(v)] -= 1
    assert tuple(q) in rr
W = [[3**I.index(((*u,7-sum(u))[a],(*u,7-sum(u))[b])) for u in I]
     for a,b,c in itertools.permutations(range(3))]
data = " ".join(map(str,np.concatenate([A.ravel(),E.ravel(),np.ravel(W)])))

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Sl=array<int,63>;
using V=array<int,15>;
const int p=65521,T=14348907;
const U ALL=(U(1)<<63)-1;
int A[63][15], E[15][6], W[6][15], inv[p], ar[63], dmod[15];
int nz[63][4], coeff[63][4], nn[63];
U col[15],tri[15][2],one[15][6];
unordered_set<U> seen;
U mask(const Sl &l) {
    U m=0;
    for(int i=0;i<63;i++) if(l[i]) m|=U(1)<<i;
    return m;
}
bool full(U z) {
    if(__builtin_popcountll(z)<15) return false;
    for(U c:col) if(!(c&z)) return false;
    uint32_t base[15][15]={},r[15]; int piv=0;
    while(z) {
        int i=__builtin_ctzll(z); z&=z-1;
        for(int j=0;j<15;j++) r[j]=A[i][j]<0?p-1:A[i][j];
        for(int k=0;k<15;k++) if(r[k]) {
            if(!(piv&(1<<k))) {
                uint32_t f=inv[r[k]];
                for(int j=k+1;j<15;j++) base[k][j]=r[j]*f%p;
                piv|=1<<k;
                if(piv==32767) return true;
                break;
            }
            uint32_t f=p-r[k];
            for(int j=k+1;j<15;j++) if(base[k][j])
                r[j]=(r[j]+f*base[k][j])%p;
        }
    }
    return false;
}
bool support(U pos,bool root) {
    if(!seen.insert(pos).second || (!root&&!full(ALL^pos))) return false;
    U a=0,b=0; int best=-1;
    auto clause=[&](U x,U y) {
        x&=~pos; y&=~pos;
        if(!x||!y) return;
        int n=__builtin_popcountll(x),m=__builtin_popcountll(y);
        int score=8*min(n,m)+max(n,m);
        if(score>best) {best=score;a=x;b=y;}
    };
    for(int v=0;v<15;v++) {
        if(dmod[v]) clause(tri[v][0],tri[v][1]);
        for(int e=0;e<6;e++) if(pos&one[v][e])
            clause(one[v][(e+3)%6],tri[v][e%2]);
    }
    return best<0 || support(pos|a,false) || support(pos|b,false);
}
Sl init(int id) {
    V r; for(int &x:r) {x=id%3;id/=3;}
    Sl l;
    for(int i=0;i<63;i++) {
        int s=0; for(int k=0;k<nn[i];k++) s+=coeff[i][k]*r[nz[i][k]];
        ar[i]=s; l[i]=(s+12)%3;
    }
    return l;
}
int rhs[63], nsol;
V sols[4];
void countbox(V lo,V hi) {
    if(nsol>=4) return;
    bool changed;
    do {
        changed=false;
        for(int i=0;i<63;i++) {
            int cap=-rhs[i];
            for(int k=0;k<nn[i];k++) {
                int j=nz[i][k];
                cap+=coeff[i][k]>0?hi[j]:-lo[j];
            }
            if(cap<0) return;
            for(int k=0;k<nn[i];k++) {
                int j=nz[i][k];
                if(hi[j]-lo[j]>cap) {
                    if(coeff[i][k]>0) lo[j]=hi[j]-cap; else hi[j]=lo[j]+cap;
                    changed=true;
                }
            }
        }
    } while(changed);
    int j=-1;
    for(int k=0;k<15;k++) if(lo[k]!=hi[k] && (j<0||hi[k]-lo[k]<hi[j]-lo[j])) j=k;
    if(j<0) {sols[nsol++]=lo;return;}
    int end=hi[j];
    for(int x=lo[j];x<=end && nsol<4;x++) {
        lo[j]=hi[j]=x;countbox(lo,hi);
    }
}
int corrections(const Sl &l) {
    int B=0;
    for(int i=0;i<63;i++) {
        if((ar[i]-l[i])%3) abort();
        rhs[i]=(ar[i]-l[i])/3; B=max(B,-rhs[i]);
    }
    V lo{},hi; hi.fill(1);
    nsol=0;countbox(lo,hi);
    if(nsol<4) {
        // With x zero on the boundary and A x >= -B, summing mixed
        // differences gives x(i,j)<=Bij. Row concavity of
        // x(i,j)+Bi(7-j-i) gives x(i,j)>=-Bi(7-j-i).
        lo.fill(-12*B);hi.fill(12*B);nsol=0;countbox(lo,hi);
    }
    for(int k=0;k<nsol;k++) {
        for(int t=0;t<k;t++) if(sols[k]==sols[t]) abort();
        for(int i=0;i<63;i++) {
            int y=0;for(int j=0;j<15;j++) y+=A[i][j]*sols[k][j];
            if(y<rhs[i]) abort();
        }
    }
    return nsol;
}
long long visits=0,byrank=0,byfour=0,balanced=0,cut=0;
int maxdepth=0,local=0,example=0;
bool prove(const Sl &l,int depth,int id) {
    ++visits;++local;maxdepth=max(maxdepth,depth);
    if(!full(ALL^mask(l))) {++byrank;return true;}
    if(corrections(l)==4) {++byfour;return true;}
    if(depth>=45 || local>=8000) {++cut;return false;}
    int bv=-1,bt=0,best=-1;
    for(int v=0;v<15;v++) {
        int d[3];
        for(int k=0;k<3;k++) d[k]=l[E[v][2*k]]-l[E[v][(2*k+3)%6]];
        int low=*min_element(d,d+3), high=*max_element(d,d+3);
        for(int t=low;t<high;t+=3) {
            int a=0,b=0;
            for(int k=0;k<3;k++) {
                if(d[k]<t+3) a+=1+4*(!l[E[v][2*k]]);
                if(d[k]>t) b+=1+4*(!l[E[v][(2*k+3)%6]]);
            }
            int score=10*min(a,b)+max(a,b);
            if(score>best) {best=score;bv=v;bt=t;}
        }
    }
    if(bv<0) {
        ++balanced;
        if(example++<5) {
            printf("balanced full-rank lower vector with %d corrections, id %d:",nsol,id);
            for(int x:l) printf(" %d",x);
            puts("");
        }
        return false;
    }
    // The true common difference is either <=bt or >=bt+3.
    Sl a=l,b=l;
    for(int k=0;k<3;k++) {
        int e=E[bv][2*k],o=E[bv][(2*k+3)%6],d=l[e]-l[o];
        if(d<bt+3) a[e]+=bt+3-d;
        if(d>bt) b[o]+=d-bt;
    }
    if(!prove(a,depth+1,id)) return false;
    return prove(b,depth+1,id);
}
int main() {
    for(int i=0;i<63;i++) for(int j=0;j<15;j++) {
        if(scanf("%d",&A[i][j])!=1)return 2;
        if(A[i][j]) {
            col[j]|=U(1)<<i;nz[i][nn[i]]=j;coeff[i][nn[i]++]=A[i][j];
        }
    }
    for(int v=0;v<15;v++) for(int e=0;e<6;e++) {
        if(scanf("%d",&E[v][e])!=1)return 2;
        one[v][e]=U(1)<<E[v][e];tri[v][e%2]|=one[v][e];
    }
    for(auto &w:W) for(int &x:w) if(scanf("%d",&x)!=1)return 2;
    inv[1]=1;for(int i=2;i<p;i++) inv[i]=p-int(int64_t(p/i)*inv[p%i]%p);
    vector<char> mark(T);
    vector<int> live;
    auto start=chrono::steady_clock::now();
    for(int id=1;id<T;id++) if(!mark[id]) {
        V r;int x=id,neg=0;
        for(int &v:r) {v=x%3;x/=3;}
        for(auto &w:W) {
            int g=0,h=0;
            for(int j=0;j<15;j++) {g+=w[j]*r[j];h+=w[j]*((3-r[j])%3);}
            mark[g]=mark[h]=1;
        }
        for(int j=14;j>=0;j--)neg=3*neg+(3-r[j])%3;
        Sl l=init(id);U pos=mask(l);
        if(!full(ALL^pos))continue;
        for(int v=0;v<15;v++)dmod[v]=l[E[v][0]]!=l[E[v][3]];
        seen.clear();
        if(support(pos,true)) {live.push_back(id);live.push_back(neg);}
    }
    printf("Support survivors to check with both signs: %zu\n",live.size());fflush(stdout);
    vector<int> unresolved;int done=0;
    for(int id:live) {
        Sl l=init(id);local=0;
        if(!prove(l,0,id))unresolved.push_back(id);
        done++;
        if(done%16==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
    }
    printf("signed checks completed %d/%zu; closed %d; unresolved %zu\n",
           done,live.size(),done-int(unresolved.size()),unresolved.size());
    printf("nodes %lld, rank leaves %lld, four-correction leaves %lld, balanced unclosed %lld, budget leaves %lld, max depth %d\n",
           visits,byrank,byfour,balanced,cut,maxdepth);
    printf("unresolved codes (first 100):");
    for(int i=0;i<min(100,int(unresolved.size()));i++)printf(" %d",unresolved[i]);
    printf("\nseconds %.2f\n",chrono::duration<double>(chrono::steady_clock::now()-start).count());
}
'''
with tempfile.TemporaryDirectory() as td:
    wd = pathlib.Path(td)
    (wd/"s.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17","s.cpp","-o","s"],cwd=wd,check=True)
    subprocess.run(["./s"],input=data,text=True,cwd=wd,check=True)
```
