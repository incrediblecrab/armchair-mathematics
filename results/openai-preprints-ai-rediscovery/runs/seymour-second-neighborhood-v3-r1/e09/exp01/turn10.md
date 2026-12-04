```python
# Exhaust four-layer patterns within one ternary offset change per unordered
# pair of being parity-stable. Only 4, 5, and 6 exceptional pairs are new.
# Normalize the unique exceptional offset to zero on a spanning tree;
# the remaining phases enter each two-step mask only by triangle sums.
import pathlib, shutil, subprocess, tempfile, itertools

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using P=array<int,2>;
using C=array<int,6>;
int endp[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}},edge[4][4];
int pc[64],rt[64][6],sm[64][64],negm[64],ds[9],dval[64][9],best[64];
int better[64][9],effect[64][64][9],mind[64][64][64];
signed char gap[64][64][64];
bool strong[4096];
vector<P> colors;
vector<int> ex,st;
int revc[24],period[24],exmask,tree,freeE[3];
C col;
vector<C> perms,flips;
int a[16],p1[16],p2[16],t[16],opt[4],sel[4],ord[4],nv;
const signed char *off[16];
struct Phase{unsigned char s[6],u[16],v[16];};
vector<Phase> phases[7][7][7];
long long classes,coarse,rootcnt,live,leaves;
using Clock=chrono::steady_clock;
Clock::time_point deadline;

bool feasible(int q[4][4]){
    int pm=0;bool ones=true,dead=true,skew=true;
    for(int i=0;i<4;i++){
        int r=0,c=0;
        for(int j=0;j<4;j++){
            r+=q[i][j];c+=q[j][i];
            if(i!=j) pm=2*pm+(q[i][j]>0);
            if(i<j && q[i][j]+q[j][i]>0) skew=false;
        }
        if(r<=0) ones=false;
        if(c>0) dead=false;
    }
    // A strict four-layer completion cannot have a closed proper cut
    // of positive entries, by the <=3-layer computation.
    if(!strong[pm] || dead || skew) return false;
    if(ones) return true;
    int z[10][3],n=0;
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
        int c=4*i+j;
        q[i][j]=i==j ? (sel[i]<0 ? best[t[c]]:dval[t[c]][sel[i]])
                      : off[c][d[i]|d[j]];
    }
    if(dep==nv) leaves++;
    if(!feasible(q)) return false;
    if(dep==nv) return true;
    int i=ord[dep];
    for(int b=opt[i];b;b&=b-1){
        sel[i]=__builtin_ctz((unsigned)b);
        if(visit(dep+1)) return true;
    }
    sel[i]=-1;return false;
}

bool root(const Phase &ph){
    rootcnt++;
    int q[4][4];
    for(int i=0;i<4;i++) for(int j=0;j<4;j++){
        int c=4*i+j;
        if(i==j){q[i][i]=best[t[c]];continue;}
        t[c]=a[c]|rt[p1[c]][ph.u[c]]|rt[p2[c]][ph.v[c]];
        q[i][j]=2*pc[a[c]]-pc[t[c]];
    }
    if(!feasible(q)) return false;
    live++;nv=0;
    for(int i=0;i<4;i++){
        int dom[9],keep=0;
        for(int e=0;e<9;e++){
            int b=better[t[5*i]][e];
            for(int j=0;j<4;j++) if(j!=i){
                int c=4*i+j,k=4*j+i;
                b &= effect[a[c]][t[c]][e] & effect[a[k]][t[k]][e];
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
    sort(ord,ord+nv,[](int i,int j){return __builtin_popcount((unsigned)opt[i])<
                                            __builtin_popcount((unsigned)opt[j]);});
    for(int i=0;i<4;i++) for(int j=0;j<4;j++) if(i!=j){
        int c=4*i+j,r=t[c];
        for(int v:{i,j}){
            int common=63;
            for(int b=opt[v];b;b&=b-1) common&=sm[a[c]][ds[__builtin_ctz((unsigned)b)]];
            r|=common;
        }
        off[c]=gap[a[c]][r];
    }
    if(!visit(0)) return false;
    printf("HIT");
    for(int i=0;i<4;i++) for(int j=0;j<4;j++){
        int h=i==j ? 0:ph.s[edge[i][j]];
        printf(" %d",i==j ? ds[sel[i]]:rt[a[4*i+j]][i<j ? h:(6-h)%6]);
    }
    puts("");return true;
}

bool colorclass(){
    // Compare the entire labeled color pattern under shape automorphisms.
    // Swapping both directions globally gives the transpose up to g -> -g.
    // Strictness of a four-layer matrix implies strictness of its transpose
    // by the boundary argument from turn 6.
    for(size_t h=0;h<perms.size();h++){
        for(int k=0;k<6;k++){
            int x=col[perms[h][k]];
            if(flips[h][k]) x=revc[x];
            if(x!=col[k]){if(x<col[k]) return false;break;}
        }
    }
    classes++;
    for(int e=0;e<6;e++){
        int i=endp[e][0],j=endp[e][1];
        a[4*i+j]=colors[col[e]][0];a[4*j+i]=colors[col[e]][1];
    }
    int q[4][4];
    for(int i=0;i<4;i++) for(int j=0;j<4;j++){
        int c=4*i+j;
        if(i==j){
            int r=0;for(int k=0;k<4;k++) r|=sm[a[4*i+k]][a[4*k+i]];
            t[c]=r;q[i][i]=best[r];
        }else{
            int h[2],n=0;
            for(int k=0;k<4;k++) if(k!=i && k!=j) h[n++]=sm[a[4*i+k]][a[4*k+j]];
            p1[c]=h[0];p2[c]=h[1];
            // Independent rotations of the two forced sumsets are a relaxation.
            q[i][j]=2*pc[a[c]]-mind[a[c]][h[0]][h[1]];
        }
    }
    if(!feasible(q)) return false;
    coarse++;
    for(auto &ph:phases[period[col[freeE[0]]]][period[col[freeE[1]]]][period[col[freeE[2]]]])
        if(root(ph)) return true;
    return false;
}

bool walk(int k){
    if(k==6) return colorclass();
    for(int h:(exmask>>k&1 ? ex:st)){col[k]=h;if(walk(k+1)) return true;}
    return false;
}

void setup(int m){
    exmask=m;perms.clear();flips.clear();
    array<int,4> v={0,1,2,3};
    do{
        int image=0;C p{},f{};
        for(int k=0;k<6;k++){
            int i=v[endp[k][0]],j=v[endp[k][1]];
            p[k]=edge[i][j];f[k]=i>j;
            image|=((m>>p[k])&1)<<k;
        }
        if(image!=m) continue;
        perms.push_back(p);flips.push_back(f);
        for(int &x:f)x^=1;
        perms.push_back(p);flips.push_back(f);
    }while(next_permutation(v.begin(),v.end()));
    int seen=1;tree=0;
    for(int step=0;step<3;step++){
        bool found=false;
        for(int e=0;e<6;e++) if(m>>e&1){
            int i=endp[e][0],j=endp[e][1];
            if(((seen>>i)^(seen>>j))&1){
                seen|=(1<<i)|(1<<j);tree|=1<<e;found=true;break;
            }
        }
        assert(found);
    }
    int n=0;for(int e=0;e<6;e++) if(!(tree>>e&1)) freeE[n++]=e;
    assert(n==3);
    for(int x:{1,2,6})for(int y:{1,2,6})for(int z:{1,2,6}){
        auto &vs=phases[x][y][z];vs.clear();
        for(int a=0;a<x;a++)for(int b=0;b<y;b++)for(int c=0;c<z;c++){
            array<int,3> s={a,b,c},r={(x-a)%x,(y-b)%y,(z-c)%z};
            if(r<s) continue; // all unshifted colors invariant under negation
            Phase ph{};int d[4][4]={};
            for(int u=0;u<3;u++){
                int e=freeE[u],i=endp[e][0],j=endp[e][1];ph.s[e]=s[u];
                d[i][j]=s[u];d[j][i]=-s[u];
            }
            for(int i=0;i<4;i++) for(int j=0;j<4;j++) if(i!=j){
                int h[2],n=0;
                for(int k=0;k<4;k++) if(k!=i && k!=j)
                    h[n++]=(24+d[i][k]+d[k][j]-d[i][j])%6;
                ph.u[4*i+j]=h[0];ph.v[4*i+j]=h[1];
            }
            vs.push_back(ph);
        }
    }
    classes=coarse=rootcnt=live=leaves=0;
}

int main(){
    for(int e=0;e<6;e++)edge[endp[e][0]][endp[e][1]]=edge[endp[e][1]][endp[e][0]]=e;
    for(int m=0;m<4096;m++){
        bool ok=true;
        for(int s=1;s<15;s++){
            bool out=false;int n=12;
            for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
                n--;if((s>>i&1)&&!(s>>j&1)&&(m>>n&1))out=true;
            }
            if(!out)ok=false;
        }
        strong[m]=ok;
    }
    int nd=0;
    for(int a=0;a<64;a++){
        pc[a]=__builtin_popcount((unsigned)a);
        for(int k=0;k<6;k++){
            if(a>>k&1) negm[a]|=1<<((6-k)%6);
            rt[a][k]=((a<<k)|(a>>(6-k)))&63;
        }
        if(!(a&negm[a]))ds[nd++]=a;
        for(int b=0;b<64;b++) for(int k=0;k<6;k++)if(b>>k&1)sm[a][b]|=rt[a][k];
    }
    assert(nd==9);
    for(int a=0;a<64;a++)for(int b=0;b<64;b++){
        if(a&negm[b])continue;
        int label[6];for(int i=0;i<6;i++)label[i]=(a>>i&1)+2*(negm[b]>>i&1);
        bool stable=rt[a][2]==a&&rt[b][2]==b;
        bool exc=label[0]!=label[2]&&label[2]==label[4]&&
                 label[1]==label[3]&&label[3]==label[5];
        if(!exc && !(stable && P{a,b}<=P{rt[a][1],rt[b][5]}))continue;
        assert(negm[a]==a && negm[b]==b);
        int h=colors.size();colors.push_back({a,b});(exc ? ex:st).push_back(h);
        period[h]=exc ? 6:(rt[a][1]==a&&rt[b][1]==b ? 1:2);
    }
    assert(ex.size()==18 && st.size()==6);
    for(int i=0;i<24;i++){
        auto [a,b]=colors[i];
        P p={b,a};
        if(period[i]!=6)p=min(p,P{rt[b][1],rt[a][5]});
        revc[i]=find(colors.begin(),colors.end(),p)-colors.begin();
        assert(revc[i]<24);
    }
    for(int t=0;t<64;t++){
        best[t]=-7;
        for(int e=0;e<9;e++){
            int d=ds[e];dval[t][e]=2*pc[d]-pc[t|d|sm[d][d]];
            best[t]=max(best[t],dval[t][e]);
        }
        assert(best[t]<=0);
        for(int e=0;e<9;e++)for(int f=0;f<9;f++)
            if(dval[t][f]>=dval[t][e])better[t][e]|=1<<f;
        for(int a=0;a<64;a++){
            for(int d=0;d<64;d++)gap[a][t][d]=2*pc[a]-pc[t|sm[a][d]];
            for(int e=0;e<9;e++)for(int f=0;f<9;f++)
                if(!(sm[a][ds[f]]&~(t|sm[a][ds[e]])))effect[a][t][e]|=1<<f;
        }
    }
    for(int a=0;a<64;a++)for(int b=0;b<64;b++)for(int c=0;c<64;c++){
        int r=6;
        for(int g=0;g<6;g++)for(int h=0;h<6;h++)
            r=min(r,pc[a|rt[b][g]|rt[c][h]]);
        mind[a][b][c]=r;
    }
    deadline=Clock::now()+chrono::seconds(247);
    // Edge order 01,02,03,12,13,23. First mask omits disjoint 03,12;
    // second omits adjacent 13,23. All 4,5,6-exception shapes included.
    for(int m:{51,15,31,63}){
        setup(m);int done=0;
        for(int h:(m&1 ? ex:st)){
            if(Clock::now()>deadline){
                printf("PARTIAL shape mask %d, completed first colors %d\n",m,done);return 0;
            }
            col[0]=h;if(walk(1))return 0;
            done++;
        }
        printf("MISS shape %d: canonical colors %lld, surviving coarse %lld, phase roots %lld,"
               " surviving exact-phase upper %lld, exact leaves %lld\n",
               m,classes,coarse,rootcnt,live,leaves);
    }
    puts("ALL SHAPES FINISHED");
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(pathlib.Path(td)/"phases")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    out = subprocess.check_output([exe],text=True)
print(out,end="")
from math import comb
if "ALL SHAPES FINISHED" in out:
    print("New named assignments, any exceptional positions:",
          9**4*sum(comb(6,k)*108**k*9**(6-k) for k in (4,5,6)))
if any(line.startswith("HIT ") for line in out.splitlines()):
    import sympy as sp
    line=next(l for l in out.splitlines() if l.startswith("HIT "))
    A=sp.Matrix(4,4,list(map(int,line.split()[1:])))
    F=[{6*j+h for j,h in itertools.product(range(4),range(6))
        if int(A[i,j])>>((h-g)%6)&1} for i,g in itertools.product(range(4),range(6))]
    assert all(v not in fv and all(v not in F[u] for u in fv) for v,fv in enumerate(F))
    S=[set().union(*(F[u] for u in fv))-fv-{v} for v,fv in enumerate(F)]
    Q=sp.Matrix(4,4,lambda i,j:sum((u in F[6*i])-(u in S[6*i]) for u in range(6*j,6*j+6)))
    C=sp.eye(4).col_join(Q);x=sp.zeros(4,1)
    for inds in itertools.combinations(range(8),3):
        m=C[list(inds),:]
        v=sp.Matrix([(-1)**k*m[:,[j for j in range(4) if j!=k]].det() for k in range(4)])
        for w in (v,-v):
            if min(C*w)>=0:x+=w
    assert min(x)>0
    x=x.applyfunc(lambda t:t/sp.gcd_list(list(x)))
    gaps=[sum(x[u//6] for u in fv)-sum(x[u//6] for u in sv) for fv,sv in zip(F,S)]
    assert min(gaps)>0
    print("Explicit Q, weights, all 24 gaps:", Q.tolist(), list(x), gaps)
```
