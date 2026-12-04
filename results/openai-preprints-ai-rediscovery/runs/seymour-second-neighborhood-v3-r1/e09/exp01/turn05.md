```python
# Four Z/6 layers with unrestricted pairs on the path 01,12,23 and
# parity-stable pairs on its complement. Turns 3-4 already cover the
# cases with fewer than three nonstable pairs. A bitset cut test uses
# the exhaustive three-layer result to prune 729 bridge tuples at once.
import itertools
import pathlib
import shutil
import subprocess
import tempfile

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using P=array<int,2>;
using U=uint64_t;
using Cell=array<unsigned char,16>;
using Clock=chrono::steady_clock;
constexpr int W=12;
int pc[64],sm[64][64],dv[64][9],best[64],dt[64][9],ef[64][64][9];
signed char gap[64][64][64];
vector<int> ds;
vector<P> pairs,st;
vector<Cell> bridges;
Cell extra[729],tree,base,arc,reach;
U pos[16][64][W];
bool ready[16][64];
int opt[4],sel[4],ord[4],nv;
const signed char *off[16];
long long paths,cutpass,live,leaves;

int rot(int a,int k){return ((a<<k)|(a>>(6-k)))&63;}
int negm(int a){
    int b=0;
    for(int i=0;i<6;i++) if(a>>i&1) b|=1<<((6-i)%6);
    return b;
}
P canon(P p){
    P lo=p;
    for(int k=1;k<6;k++) lo=min(lo,P{rot(p[0],k),rot(p[1],6-k)});
    return lo;
}
bool stable(P p){return rot(p[0],2)==p[0] && rot(p[1],2)==p[1];}
int par(int a){return (a&21 ? 1:0)+(a&42 ? 2:0);}
int expand(int p){return (p&1 ? 21:0)|(p&2 ? 42:0);}
int id(P p){return 64*p[0]+p[1];}
bool spine(int i,int j){return i-j==1 || j-i==1;}

bool strict4(const int q[4][4]){
    bool ones=true,dead=true;
    for(int i=0;i<4;i++){
        if(max({q[i][0],q[i][1],q[i][2],q[i][3]})<=0) return false;
        if(q[i][0]+q[i][1]+q[i][2]+q[i][3]<=0) ones=false;
        if(q[0][i]+q[1][i]+q[2][i]+q[3][i]>0) dead=false;
    }
    if(ones || dead) return ones;
    // x3=1; exact elimination of x0, x1, then strict bounds on x2.
    int z[10][3], n=0;
    for(int i=0;i<4;i++) if(q[i][0]<=0){
        for(int k=0;k<3;k++) z[n][k]=q[i][k+1];
        n++;
        if(q[i][0]<0) for(int j=0;j<4;j++) if(q[j][0]>0){
            for(int k=0;k<3;k++) z[n][k]=q[j][0]*q[i][k+1]-q[i][0]*q[j][k+1];
            n++;
        }
    }
    long long ln=0,ld=1,un=0,ud=0;
    auto bound=[&](int b,int c){
        if(!b) return c>0;
        if(b>0){
            if((-c)*ld>ln*b){ln=-c;ld=b;}
        }else if(!ud || c*ud<un*(-b)){un=c;ud=-b;}
        return !ud || ln*ud<un*ld;
    };
    for(int i=0;i<n;i++) if(z[i][0]<=0){
        if(!bound(z[i][1],z[i][2])) return false;
        if(z[i][0]<0) for(int j=0;j<n;j++) if(z[j][0]>0)
            if(!bound(z[j][0]*z[i][1]-z[i][0]*z[j][1],
                      z[j][0]*z[i][2]-z[i][0]*z[j][2])) return false;
    }
    return true;
}

bool visit(int dep){
    int q[4][4],d[4];
    for(int i=0;i<4;i++) d[i]=sel[i]<0 ? 0:ds[sel[i]];
    for(int i=0;i<4;i++) for(int j=0;j<4;j++){
        int h=4*i+j;
        q[i][j]=i==j ? (sel[i]<0 ? best[reach[h]]:dv[reach[h]][sel[i]])
                      : off[h][d[i]|d[j]];
    }
    if(dep==nv) leaves++;
    if(!strict4(q)) return false;
    if(dep==nv){
        printf("HIT");
        for(int i=0;i<4;i++) for(int j=0;j<4;j++)
            printf(" %d",i==j ? d[i]:arc[4*i+j]);
        puts("");
        return true;
    }
    int i=ord[dep];
    for(int b=opt[i];b;b&=b-1){
        sel[i]=__builtin_ctz((unsigned)b);
        if(visit(dep+1)) return true;
    }
    sel[i]=-1;
    return false;
}

bool root(int h){
    int q[4][4];
    for(int c=0;c<16;c++){
        arc[c]=tree[c]|bridges[h][c];
        reach[c]=base[c]|extra[h][c];
        q[c/4][c%4]=c%5==0 ? best[reach[c]]:2*pc[arc[c]]-pc[reach[c]];
    }
    if(!strict4(q)) return false;
    live++;nv=0;
    for(int i=0;i<4;i++){
        int dom[9],keep=0;
        for(int e=0;e<9;e++){
            int b=dt[reach[5*i]][e];
            for(int j=0;j<4;j++) if(j!=i){
                int c=4*i+j,h=4*j+i;
                b &= ef[arc[c]][reach[c]][e] & ef[arc[h]][reach[h]][e];
            }
            dom[e]=b;
        }
        for(int e=0;e<9;e++){
            bool ok=true;
            for(int b=dom[e]&~(1<<e);b;b&=b-1){
                int f=__builtin_ctz((unsigned)b);
                if(f<e || !(dom[f]>>e&1)){ok=false;break;}
            }
            if(ok) keep|=1<<e;
        }
        assert(keep);
        opt[i]=keep;
        if(keep&(keep-1)){sel[i]=-1;ord[nv++]=i;}
        else sel[i]=__builtin_ctz((unsigned)keep);
    }
    sort(ord,ord+nv,[](int a,int b){
        return __builtin_popcount((unsigned)opt[a])<__builtin_popcount((unsigned)opt[b]);
    });
    for(int i=0;i<4;i++) for(int j=0;j<4;j++) if(i!=j){
        int c=4*i+j,a=arc[c],t=reach[c];
        for(int u:{i,j}){
            int common=63;
            for(int b=opt[u];b;b&=b-1) common&=sm[a][ds[__builtin_ctz((unsigned)b)]];
            t|=common;
        }
        off[c]=gap[a][t];
    }
    return visit(0);
}

// A path using a chord has a parity-stable summand, so its sumset
// depends on the other summand only through the parities occupied.
void profile(int x,int y,int z){
    Cell t{};
    int pf[]={x,y,z};
    for(int i=0;i<3;i++){
        t[5*i+1]=expand(pf[i]%4);
        t[5*i+4]=expand(pf[i]/4);
    }
    for(int h=0;h<729;h++){
        const Cell &b=bridges[h];
        for(int i=0;i<4;i++) for(int j=0;j<4;j++){
            int c=4*i+j, a=b[c];
            for(int k=0;k<4;k++) if(k!=i && k!=j && !(spine(i,k)&&spine(k,j))){
                int u=4*i+k,v=4*k+j;
                a |= sm[t[u]|b[u]][t[v]|b[v]];
            }
            extra[h][c]=a;
        }
    }
    for(auto &row:ready) fill(row,row+64,false);
}

bool path(P p,P q,P r){
    paths++;
    P s[]={p,q,r};
    for(int i=0;i<3;i++){tree[5*i+1]=s[i][0];tree[5*i+4]=s[i][1];}
    for(int i=0;i<4;i++) for(int j=0;j<4;j++){
        int c=4*i+j,a=tree[c];
        for(int k=0;k<4;k++) a|=sm[tree[4*i+k]][tree[4*k+j]];
        base[c]=a;
    }
    const U *b[16]={};
    for(int c=0;c<16;c++) if(c%5){
        int m=base[c];
        // For a spine cell the tree has no two-step path, hence
        // base[c]=tree[c]. For a chord cell tree[c] is always empty.
        b[c]=pos[c][m];
        if(ready[c][m]) continue;
        ready[c][m]=true;
        fill(pos[c][m],pos[c][m]+W,0);
        for(int h=0;h<729;h++)
            if(2*pc[tree[c]|bridges[h][c]]>pc[m|extra[h][c]])
                pos[c][m][h/64]|=U(1)<<(h%64);
    }
    // Every nonempty proper subset needs a positive outgoing cell.
    // Otherwise a strict witness restricts to that subset: dropping
    // the other layers deletes no surviving first offsets and creates
    // no second offsets. Such a strict graph on <=3 layers was excluded
    // in turn 2 (pad 1-2 layers to three with sources pointing to all
    // original vertices). Adding internal arcs cannot increase any
    // off-diagonal gap. Test all 14 cuts on the upper matrices.
    for(int w=0;w<W;w++){
        U a=b[1][w],c=b[2][w],d=b[3][w],e=b[4][w],f=b[6][w],g=b[7][w],
          h=b[8][w],j=b[9][w],k=b[11][w],l=b[12][w],m=b[13][w],n=b[14][w];
        U yes=(a|c|d)&(e|f|g)&(h|j|k)&(l|m|n)
             &(e|h|l)&(a|j|m)&(c|f|n)&(d|g|k)
             &(c|d|f|g)&(a|d|j|k)&(a|c|m|n)
             &(e|g|h|k)&(e|f|l|n)&(h|j|l|m);
        cutpass+=__builtin_popcountll(yes);
        for(;yes;yes&=yes-1)
            if(root(64*w+__builtin_ctzll(yes))) return true;
    }
    return false;
}

int main(){
    int idx[4096]={},orb[4096]={};
    for(int a=0;a<64;a++){
        pc[a]=__builtin_popcount((unsigned)a);
        if(!(a&negm(a))) ds.push_back(a);
        for(int b=0;b<64;b++){
            for(int k=0;k<6;k++) if(b>>k&1) sm[a][b]|=rot(a,k);
            if(a&negm(b)) continue;
            P p={a,b},t=canon(p);
            if(stable(p)){st.push_back(p);continue;}
            orb[id(t)]++;
            if(p==t){idx[id(p)]=pairs.size();pairs.push_back(p);}
        }
    }
    assert(ds.size()==9 && st.size()==9);
    for(P a:st) for(P b:st) for(P c:st){
        Cell v{};
        v[2]=a[0];v[8]=a[1];v[3]=b[0];v[12]=b[1];v[7]=c[0];v[13]=c[1];
        bridges.push_back(v);
    }
    for(int t=0;t<64;t++){
        best[t]=-7;
        for(int e=0;e<9;e++){
            int d=ds[e];dv[t][e]=2*pc[d]-pc[t|d|sm[d][d]];
            best[t]=max(best[t],dv[t][e]);
        }
        for(int e=0;e<9;e++) for(int f=0;f<9;f++)
            if(dv[t][f]>=dv[t][e]) dt[t][e]|=1<<f;
        for(int a=0;a<64;a++){
            for(int s=0;s<64;s++) gap[a][t][s]=2*pc[a]-pc[t|sm[a][s]];
            for(int e=0;e<9;e++) for(int f=0;f<9;f++)
                if(!(sm[a][ds[f]]&~(t|sm[a][ds[e]]))) ef[a][t][e]|=1<<f;
        }
    }
    int N=pairs.size(),tr[130][4],pf[130];
    vector<int> buckets[16],central;
    for(int i=0;i<N;i++){
        P p=pairs[i];
        pf[i]=par(p[0])+4*par(p[1]);
        buckets[pf[i]].push_back(i);
        for(int g=0;g<4;g++){
            P t=p;
            if(g&1) swap(t[0],t[1]); // reverse the path
            if(g&2) t={negm(t[0]),negm(t[1])}; // reflect all group coordinates
            tr[i][g]=idx[id(canon(t))];
        }
        if(i==*min_element(tr[i],tr[i]+4)) central.push_back(i);
    }
    auto start=Clock::now();
    int finished=0,centralNamed=0;
    long long logPaths=0,logCut=0,logLive=0,logLeaves=0;
    for(int q:central){
        for(int u=0;u<16;u++) for(int v=0;v<16;v++){
            if(buckets[u].empty() || buckets[v].empty()) continue;
            if(Clock::now()-start>chrono::seconds(250)) goto done;
            profile(u,pf[q],v);
            for(int p:buckets[u]) for(int r:buckets[v]){
                bool ok=true;
                for(int g=1;g<4;g++) if(tr[q][g]==q){
                    P alt=(g&1)?P{tr[r][g],tr[p][g]}:P{tr[p][g],tr[r][g]};
                    if(alt<P{p,r}) ok=false;
                }
                if(ok && path(pairs[p],pairs[q],pairs[r])) return 0;
            }
        }
        for(int g=0;g<4;g++)
            if(find(tr[q],tr[q]+g,tr[q][g])==tr[q]+g)
                centralNamed+=orb[id(pairs[tr[q][g]])];
        finished++;
        logPaths=paths;logCut=cutpass;logLive=live;logLeaves=leaves;
    }
    done:
    printf("MISS for completed central types %d/%zu; %d/720 named central pairs\n",
           finished,central.size(),centralNamed);
    printf("Completed canonical paths %lld; bridge tuples %lld; strong upper %lld; "
           "feasible strong upper %lld; exact leaves %lld\n",
           logPaths,729*logPaths,logCut,logLive,logLeaves);
    printf("New named assignments, fixed exceptional path: %lld\n",
           centralNamed*720LL*720*4782969LL);
    if(finished<(int)central.size()){
        P t=pairs[central[finished]];
        printf("First unfinished canonical central pair (%d,%d), lexicographic order.\n",t[0],t[1]);
    }else{
        assert(centralNamed==720);
        puts("All three-nonstable-edge paths exhausted.");
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(pathlib.Path(td)/"path")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    out = subprocess.check_output([exe],text=True)
print(out,end="")
if out.startswith("HIT"):
    import sympy as sp
    A = sp.Matrix(4,4,list(map(int,out.split()[1:])))
    F = [{6*j+h for j,h in itertools.product(range(4),range(6))
          if int(A[i,j]) >> ((h-g)%6) & 1}
         for i,g in itertools.product(range(4),range(6))]
    assert all(v not in fv and all(v not in F[u] for u in fv)
               for v,fv in enumerate(F))
    S = [set().union(*(F[u] for u in fv))-fv-{v} for v,fv in enumerate(F)]
    Q = sp.Matrix(4,4,lambda i,j: sum((u in F[6*i])-(u in S[6*i])
                                     for u in range(6*j,6*j+6)))
    C = sp.eye(4).col_join(Q)
    x = sp.zeros(4,1)
    for inds in itertools.combinations(range(8),3):
        m = C[list(inds),:]
        v = sp.Matrix([(-1)**k*m[:,[j for j in range(4) if j!=k]].det()
                       for k in range(4)])
        for w in (v,-v):
            if min(C*w)>=0:
                x += w
    assert min(x)>0
    x = x.applyfunc(lambda t:t/sp.gcd_list(list(x)))
    gaps = [sum(x[u//6] for u in fv)-sum(x[u//6] for u in sv)
            for fv,sv in zip(F,S)]
    assert min(gaps)>0
    print("Explicit Q, integer weights, all 24 gaps:",Q.tolist(),list(x),gaps)
```
