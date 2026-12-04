```python
# Four Z/6 layers, arbitrary internals. Five unordered cross pairs are
# complete bipartite orientations; the sixth is unrestricted. A complete
# pair can still split both parity classes in both directions. Its forced
# diagonal returns have a useful exact form: G minus its stabilizer.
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
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using P=array<int,2>;
using C=array<int,6>;
using Clock=chrono::steady_clock;
const int ends[6][2]={{0,1},{2,3},{0,2},{0,3},{1,2},{1,3}};
int eid[4][4],pc[64],rot[64][6],negm[64],sm[64][64],ds[9];
int can[4096],ix[4096],period[130],tr[130][4],orb[130],ret[130];
vector<P> colors;
vector<int> full,outer;
C col;
vector<C> perm,transf;
int dd[64][9],best[64],domd[64][9],domc[64][64][9];
signed char gap[64][64][64],minreach[64][64][64];
bool strong[4096];
int a[16],via[16][2],t[16],opt[4],sel[4],ord[4],nv;
const signed char *off[16];
long long classes,coarse,roots,live,leaves;
struct Phase { unsigned char d[6],s[16][2]; };
map<C,vector<Phase>> phasecache;

int id(int a,int b){return 64*a+b;}

bool feasible(const int q[4][4]){
    int pm=0; bool ones=true,dead=true,skew=true;
    for(int i=0;i<4;i++){
        int r=0,c=0;
        for(int j=0;j<4;j++){
            r+=q[i][j];c+=q[j][i];
            if(i!=j) pm=2*pm+(q[i][j]>0);
            if(i<j && q[i][j]+q[j][i]>0) skew=false;
        }
        if(r<=0)ones=false;
        if(c>0)dead=false;
    }
    // A strict completion needs a positive edge across every proper cut:
    // otherwise deletion gives a <=3-layer strict example (turn 2).
    // skew excludes x^T Q x > 0 since all diagonal upper bounds are <=0.
    if(!strong[pm] || dead || skew)return false;
    if(ones)return true;
    int z[10][3],n=0;
    for(int i=0;i<4;i++)if(q[i][0]<=0){
        for(int k=0;k<3;k++)z[n][k]=q[i][k+1];
        n++;
        if(q[i][0]<0)for(int j=0;j<4;j++)if(q[j][0]>0){
            for(int k=0;k<3;k++)z[n][k]=q[j][0]*q[i][k+1]-q[i][0]*q[j][k+1];
            n++;
        }
    }
    long long ln=0,ld=1,un=0,ud=0;
    auto bound=[&](int b,int c){
        if(!b)return c>0;
        if(b>0){
            if((-c)*ld>ln*b){ln=-c;ld=b;}
        }else if(!ud || c*ud<un*(-b)){un=c;ud=-b;}
        return !ud || ln*ud<un*ld;
    };
    for(int i=0;i<n;i++)if(z[i][0]<=0){
        if(!bound(z[i][1],z[i][2]))return false;
        if(z[i][0]<0)for(int j=0;j<n;j++)if(z[j][0]>0)
            if(!bound(z[j][0]*z[i][1]-z[i][0]*z[j][1],
                      z[j][0]*z[i][2]-z[i][0]*z[j][2]))return false;
    }
    return true;
}

bool visit(int dep){
    int q[4][4],d[4];
    for(int i=0;i<4;i++)d[i]=sel[i]<0 ? 0:ds[sel[i]];
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        int c=4*i+j;
        q[i][j]=i==j ? (sel[i]<0 ? best[t[c]]:dd[t[c]][sel[i]])
                      : off[c][d[i]|d[j]];
    }
    if(dep==nv)leaves++;
    if(!feasible(q))return false;
    if(dep==nv)return true;
    int i=ord[dep];
    for(int b=opt[i];b;b&=b-1){
        sel[i]=__builtin_ctz((unsigned)b);
        if(visit(dep+1))return true;
    }
    sel[i]=-1;return false;
}

bool root(const Phase &ph){
    int q[4][4];roots++;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        int c=4*i+j;
        if(i==j){q[i][i]=best[t[c]];continue;}
        t[c]=a[c]|rot[via[c][0]][ph.s[c][0]]|rot[via[c][1]][ph.s[c][1]];
        q[i][j]=2*pc[a[c]]-pc[t[c]];
    }
    if(!feasible(q))return false;
    live++;nv=0;
    for(int i=0;i<4;i++){
        int dom[9],keep=0;
        for(int e=0;e<9;e++){
            int b=domd[t[5*i]][e];
            for(int j=0;j<4;j++)if(j!=i){
                int c=4*i+j,k=4*j+i;
                b &= domc[a[c]][t[c]][e] & domc[a[k]][t[k]][e];
            }
            dom[e]=b;
        }
        for(int e=0;e<9;e++){
            bool ok=true;
            for(int b=dom[e]&~(1<<e);b;b&=b-1){
                int f=__builtin_ctz((unsigned)b);
                if(f<e || !(dom[f]>>e&1)){ok=false;break;}
            }
            if(ok)keep|=1<<e;
        }
        assert(keep);
        opt[i]=keep;
        if(keep&(keep-1)){sel[i]=-1;ord[nv++]=i;}
        else sel[i]=__builtin_ctz((unsigned)keep);
    }
    sort(ord,ord+nv,[](int i,int j){return __builtin_popcount((unsigned)opt[i])<
                                            __builtin_popcount((unsigned)opt[j]);});
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
        int c=4*i+j,r=t[c];
        for(int v:{i,j}){
            int common=63;
            for(int b=opt[v];b;b&=b-1)common&=sm[a[c]][ds[__builtin_ctz((unsigned)b)]];
            r|=common;
        }
        off[c]=gap[a[c]][r];
    }
    if(!visit(0))return false;
    printf("HIT");
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        int h=i==j ? 0:ph.d[eid[i][j]];
        printf(" %d",i==j ? ds[sel[i]]:rot[a[4*i+j]][i<j ? h:(6-h)%6]);
    }
    puts("");return true;
}

const vector<Phase>& phases(C p){
    auto [it,newkey]=phasecache.try_emplace(p);
    auto &vs=it->second;
    if(!newkey)return vs;
    // Fix phases along a spanning tree of maximum orbit-period product.
    // Residual vertex translations preserving the tree act on three chords.
    int bt=0,score=0,ee[3],ch[3];
    for(int m=0;m<64;m++)if(__builtin_popcount((unsigned)m)==3){
        int seen=1,prod=1;
        for(int e=0;e<6;e++)if(m>>e&1)prod*=p[e];
        if(prod<=score)continue;
        for(int k=0;k<3;k++)for(int e=0;e<6;e++)if(m>>e&1){
            int s=(1<<ends[e][0])|(1<<ends[e][1]);
            if(seen&s)seen|=s;
        }
        if(seen==15){bt=m;score=prod;}
    }
    assert(score);
    int nt=0,nc=0;
    for(int e=0;e<6;e++){if(bt>>e&1)ee[nt++]=e;else ch[nc++]=e;}
    vector<array<int,3>> shifts;
    for(int b=0;b<6;b++)for(int c=0;c<6;c++)for(int d=0;d<6;d++){
        int w[4]={0,b,c,d};bool ok=true;
        for(int e:ee)if((w[ends[e][1]]-w[ends[e][0]])%p[e])ok=false;
        if(ok){
            array<int,3>s;
            for(int k=0;k<3;k++){
                int e=ch[k];s[k]=(6+w[ends[e][1]]-w[ends[e][0]])%p[e];
            }
            shifts.push_back(s);
        }
    }
    sort(shifts.begin(),shifts.end());
    shifts.erase(unique(shifts.begin(),shifts.end()),shifts.end());
    for(int b=0;b<p[ch[0]];b++)for(int c=0;c<p[ch[1]];c++)for(int d=0;d<p[ch[2]];d++){
        array<int,3>x={b,c,d};bool ok=true;
        for(auto s:shifts){
            for(int k=0;k<3;k++)s[k]=(x[k]+s[k])%p[ch[k]];
            if(s<x){ok=false;break;}
        }
        if(!ok)continue;
        Phase ph{};int w[4][4]={};
        for(int k=0;k<3;k++){
            int e=ch[k],i=ends[e][0],j=ends[e][1];
            ph.d[e]=x[k];w[i][j]=x[k];w[j][i]=-x[k];
        }
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
            int n=0;
            for(int k=0;k<4;k++)if(k!=i&&k!=j)
                ph.s[4*i+j][n++]=(24+w[i][k]+w[k][j]-w[i][j])%6;
        }
        vs.push_back(ph);
    }
    return vs;
}

bool pattern(){
    for(size_t h=0;h<perm.size();h++)for(int e=0;e<6;e++){
        int j=tr[col[perm[h][e]]][transf[h][e]];
        if(j!=col[e]){if(j<col[e])return false;break;}
    }
    classes++;
    C p;
    for(int i=0;i<4;i++)t[5*i]=0;
    for(int e=0;e<6;e++){
        auto [b,c]=colors[col[e]];
        int i=ends[e][0],j=ends[e][1],r=ret[col[e]];
        a[4*i+j]=b;a[4*j+i]=c;t[5*i]|=r;t[5*j]|=r;
        p[e]=period[col[e]];
    }
    int q[4][4];
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        int c=4*i+j;
        if(i==j){q[i][i]=best[t[c]];continue;}
        int n=0;
        for(int k=0;k<4;k++)if(k!=i&&k!=j)via[c][n++]=sm[a[4*i+k]][a[4*k+j]];
        q[i][j]=2*pc[a[c]]-minreach[a[c]][via[c][0]][via[c][1]];
    }
    if(!feasible(q))return false;
    coarse++;
    for(auto &ph:phases(p))if(root(ph))return true;
    return false;
}
bool walk(int k){
    if(k==6)return pattern();
    for(int v:full){col[k]=v;if(walk(k+1))return true;}
    return false;
}

int main(){
    for(int e=0;e<6;e++)eid[ends[e][0]][ends[e][1]]=eid[ends[e][1]][ends[e][0]]=e;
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
            rot[a][k]=((a<<k)|(a>>(6-k)))&63;
            if(a>>k&1)negm[a]|=1<<((6-k)%6);
        }
        if(!(a&negm[a]))ds[nd++]=a;
        for(int b=0;b<64;b++)for(int k=0;k<6;k++)if(b>>k&1)sm[a][b]|=rot[a][k];
    }
    assert(nd==9);
    for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(!(a&negm[b])){
        int c=id(a,b);
        for(int k=1;k<6;k++)c=min(c,id(rot[a][k],rot[b][6-k]));
        can[id(a,b)]=c;
        if(c!=id(a,b))continue;
        int i=colors.size();colors.push_back({a,b});ix[c]=i;
        int p=1;
        while(p<6 && (rot[a][p]!=a || rot[b][6-p]!=b))p++;
        period[i]=p;orb[i]=p;ret[i]=sm[a][b];
        if(pc[a]+pc[b]==6){
            int chk=0;
            for(int k=0;k<6;k++)if(rot[a][k]!=a)chk|=1<<k;
            assert(chk==ret[i]);
            full.push_back(i);
        }
    }
    assert(colors.size()==130 && full.size()==14);
    for(int i=0;i<130;i++){
        auto [a,b]=colors[i];
        tr[i][0]=i;tr[i][1]=ix[can[id(b,a)]];
        tr[i][2]=ix[can[id(negm[a],negm[b])]];
        tr[i][3]=ix[can[id(negm[b],negm[a])]];
        if(i==*min_element(tr[i],tr[i]+4))outer.push_back(i);
    }
    // Preserve the marked pair as a set. Global negation is an
    // isomorphism; global reversal is safe by the 4-layer boundary
    // argument in turn 6 (the reverse has layer matrix Q^T).
    array<int,4> v={0,1,2,3};
    do{
        if(eid[v[0]][v[1]]!=0)continue;
        for(int g=0;g<4;g++){
            C b,c;
            for(int e=0;e<6;e++){
                int i=v[ends[e][0]],j=v[ends[e][1]];
                b[e]=eid[i][j];c[e]=g^(i>j);
            }
            perm.push_back(b);transf.push_back(c);
        }
    }while(next_permutation(v.begin(),v.end()));
    for(int t=0;t<64;t++){
        best[t]=-7;
        for(int e=0;e<9;e++){
            int d=ds[e];dd[t][e]=2*pc[d]-pc[t|d|sm[d][d]];
            best[t]=max(best[t],dd[t][e]);
        }
        assert(best[t]<=0);
        for(int e=0;e<9;e++)for(int f=0;f<9;f++)
            if(dd[t][f]>=dd[t][e])domd[t][e]|=1<<f;
        for(int a=0;a<64;a++){
            for(int d=0;d<64;d++)gap[a][t][d]=2*pc[a]-pc[t|sm[a][d]];
            for(int e=0;e<9;e++)for(int f=0;f<9;f++)
                if(!(sm[a][ds[f]]&~(t|sm[a][ds[e]])))domc[a][t][e]|=1<<f;
        }
    }
    for(int a=0;a<64;a++)for(int b=0;b<64;b++)for(int c=0;c<64;c++){
        int h=6;
        for(int i=0;i<6;i++)for(int j=0;j<6;j++)h=min(h,pc[a|rot[b][i]|rot[c][j]]);
        minreach[a][b][c]=h;
    }
    // Finish complete-pair source families first, even if interrupted.
    stable_sort(outer.begin(),outer.end(),[](int i,int j){
        auto isfull=[](int k){return pc[colors[k][0]]+pc[colors[k][1]]==6;};
        return isfull(i)>isfull(j);
    });
    auto deadline=Clock::now()+chrono::seconds(240);
    int finished=0,named=0,namedFull=0;
    for(int h:outer){
        if(Clock::now()>deadline)break;
        col[0]=h;if(walk(1))return 0;
        for(int g=0;g<4;g++)if(find(tr[h],tr[h]+g,tr[h][g])==tr[h]+g){
            named+=orb[tr[h][g]];
            if(pc[colors[h][0]]+pc[colors[h][1]]==6)namedFull+=orb[tr[h][g]];
        }
        finished++;
    }
    printf("MISS completed marked-pair orbits %d/%zu; named marked pairs %d/729, full %d/64\n",
           finished,outer.size(),named,namedFull);
    printf("canonical colors %lld; feasible independent-phase uppers %lld; phase roots %lld; "
           "feasible exact-phase uppers %lld; exact leaves %lld\n",classes,coarse,roots,live,leaves);
    printf("fixed marked pair: %lld named assignments\n",named*1073741824LL*6561);
    if(finished==(int)outer.size())puts("ALL COMPLETE");
    else{auto [a,b]=colors[outer[finished]];printf("first unfinished (%d,%d)\n",a,b);}
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(pathlib.Path(td) / "five_complete_pairs")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    out = subprocess.check_output([exe], text=True)
print(out, end="")
if "ALL COMPLETE" in out:
    print("Any placement, counting the all-complete patterns once:",
          (64**6 + 6*(729-64)*64**5)*9**4)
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
            if min(C*w)>=0: x += w
    assert min(x)>0
    x = x.applyfunc(lambda t:t/sp.gcd_list(list(x)))
    gaps = [sum(x[u//6] for u in fv)-sum(x[u//6] for u in sv) for fv,sv in zip(F,S)]
    assert min(gaps)>0
    print("Explicit Q, weights, all 24 gaps:", Q.tolist(), list(x), gaps)
```
