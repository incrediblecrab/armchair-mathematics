```python
import itertools, math, shutil, subprocess, tempfile
from pathlib import Path

V = [(i,j) for i in range(9) for j in range(9-i)]
I = [p for p in V if min(*p,8-sum(p))>0]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(p):
    return {(p[0]+a,p[1]+b) for a,b in D} & set(V)
E = [(v,w) for v in V for w in sorted(nbr(v)) if v<w and len(nbr(v)&nbr(w))==2]
A = [[int(p in (v,w))-int(p in nbr(v)&nbr(w)) for p in I] for v,w in E]
Q = []
for i,j in I:
    e = [E.index(tuple(sorted(((i,j),(i+a,j+b))))) for a,b in D]
    Q.append([e[z] for z in (0,3,4,1,2,5)])
G = [[I.index(tuple((i,j,8-i-j)[l] for l in p[:2])) for i,j in I]
     for p in itertools.permutations(range(3))]
def init(x):
    return '{'+','.join(init(a) if isinstance(a,list) else str(a) for a in x)+'}'

# Branch on the common difference q_j of the three opposite pairs of
# INTEGRAL slacks s=RY at site j. Bounding q_j gives difference constraints
# on s. Longest-path closure simultaneously propagates all 21 sites; a
# positive cycle is an exact infeasibility certificate, independent of size.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std;
using Z=long long;
constexpr int N=21,M=84,P=2147483647;
constexpr unsigned ALL=(1u<<N)-1;
int A[M][N]=@A,Q[N][6]=@Q,G[6][N]=@G;
using Iv=array<int,M>;using Xv=array<int,N>;
using Clock=chrono::steady_clock;auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
struct Row{int n=0,j[4],c[4];unsigned pos=0,neg=0;};
Row rows[M];Iv ar;unsigned S,T;
int invert(int x){
    if(x==1||x==P-1)return x;
    Z a=x,b=1;for(int e=P-2;e;e/=2,a=a*a%P)if(e&1)b=b*a%P;return b;
}
bool rankfull(const Iv& s,unsigned cols){
    int need=__builtin_popcount(cols),nr=0,idx[M];unsigned cover=0;
    for(int i=0;i<M;i++)if(3*s[i]+ar[i]==0){
        unsigned a=(rows[i].pos|rows[i].neg)&cols;
        if(a){idx[nr++]=i;cover|=a;}
    }
    if(nr<need||cover!=cols)return false;
    int B[N][N]={},rk=0;
    for(int h=0;h<nr;h++){
        auto &r=rows[idx[h]];int x[N]={};
        for(int t=0;t<r.n;t++)if((cols>>r.j[t])&1)x[r.j[t]]=r.c[t]>0?1:P-1;
        for(int p=0;p<N;p++)if(x[p]){
            if(!B[p][p]){
                int f=invert(x[p]);
                for(int j=p;j<N;j++)B[p][j]=Z(f)*x[j]%P;
                if(++rk==need)return true;
                break;
            }
            int f=x[p];for(int j=p;j<N;j++)if(B[p][j]){
                x[j]-=int(Z(f)*B[p][j]%P);
                if(x[j]<0)x[j]+=P;
            }
        }
    }
    return false;
}
int wnum,wcalls,wlimit;Xv wits[4];
void offsets(const Iv& s,Xv lo,Xv hi){
    if(wnum==4||++wcalls>wlimit)return;
    for(bool change=true;change;){
        change=false;
        for(int i=0;i<M;i++){
            int slack=s[i];auto &r=rows[i];
            for(int t=0;t<r.n;t++)slack+=r.c[t]>0?hi[r.j[t]]:-lo[r.j[t]];
            if(slack<0)return;
            for(int t=0;t<r.n;t++){
                int j=r.j[t];
                if(r.c[t]>0&&lo[j]<hi[j]-slack){lo[j]=hi[j]-slack;change=true;}
                if(r.c[t]<0&&hi[j]>lo[j]+slack){hi[j]=lo[j]+slack;change=true;}
            }
        }
    }
    int t=-1;
    for(int j=0;j<N;j++)if(lo[j]<hi[j]&&(t<0||hi[j]-lo[j]<hi[t]-lo[t]))t=j;
    if(t<0){
        for(int i=0;i<M;i++){
            int z=s[i];for(int j=0;j<N;j++)z+=A[i][j]*lo[j];
            if(z<0)abort();
        }
        for(int h=0;h<wnum;h++)if(lo==wits[h])abort();
        wits[wnum++]=lo;return;
    }
    int b=hi[t];
    for(int v=lo[t];v<=b&&wnum<4&&wcalls<=wlimit;v++){
        lo[t]=hi[t]=v;offsets(s,lo,hi);
    }
}
bool getfour(const Iv&s,int l,int u,int limit){
    Xv lo,hi;lo.fill(l);hi.fill(u);
    wnum=wcalls=0;wlimit=limit;offsets(s,lo,hi);return wnum==4;
}
constexpr int INF=100000000;
int close(Iv&s,const Xv&lo,const Xv&hi){
    for(int pass=0;pass<M;pass++){
        bool changed=false;
        for(int j=0;j<N;j++){
            if(lo[j]==-INF&&hi[j]==INF)continue;
            for(int t=0;t<6;t+=2){
                int a=Q[j][t],b=Q[j][t+1];
                if(lo[j]!=-INF&&s[a]<s[b]+lo[j]){s[a]=s[b]+lo[j];changed=true;}
                if(hi[j]!=INF&&s[b]<s[a]-hi[j]){s[b]=s[a]-hi[j];changed=true;}
                if(s[a]>100000||s[b]>100000)return 0;
            }
        }
        if(!changed)return 1;
    }
    return -1;
}
Z rleaf,bleaf,fleaf,openct,openweight,structct,structweight;
int nodes,maxnodes,openprinted;
bool tree(Iv s,Xv lo,Xv hi,int depth){
    if(++nodes>12000||depth>100||sec()>244)return false;
    int c=close(s,lo,hi);
    if(c<0){bleaf++;return true;}
    if(!c)return false;
    if(!rankfull(s,ALL)){rleaf++;return true;}
    if(getfour(s,0,1,80)||getfour(s,-1,2,350)){fleaf++;return true;}
    int best=-1,bj=-1,bp=0;
    for(int j=0;j<N;j++){
        int v[3];
        for(int t=0;t<3;t++)v[t]=s[Q[j][2*t]]-s[Q[j][2*t+1]];
        int low=*min_element(v,v+3),up=*max_element(v,v+3);
        if(low==up)continue;
        // Splitting at one of these positions forces growth on both sides.
        int cuts[5]={low,up-1,(low+up)>>1,v[1],v[1]-1};
        for(int p:cuts)if(p>=low&&p<up){
            if(p<lo[j]||p>=hi[j])abort();
            int ka=0,kb=0,ga=0,gb=0;
            for(int t=0;t<3;t++){
                int a=Q[j][2*t],b=Q[j][2*t+1];
                if(v[t]>p){ka+=(3*s[b]+ar[b]==0);ga+=min(4,v[t]-p);}
                else{kb+=(3*s[a]+ar[a]==0);gb+=min(4,p+1-v[t]);}
            }
            int score=1000*min(ka,kb)+100*(ka+kb)+10*min(ga,gb)+ga+gb;
            if(score>best){best=score;bj=j;bp=p;}
        }
    }
    if(bj<0){
        if(getfour(s,-3,4,10000)){fleaf++;return true;}
        if(openprinted++<2){
            printf("BALANCED LOWER SLACK VECTOR support=%u twos=%u s=",S,T);
            for(int a:s)printf("%d,",a);printf(" bounded_box_found=%d\n",wnum);fflush(stdout);
        }
        return false;
    }
    Xv h=hi;h[bj]=bp;
    if(!tree(s,lo,h,depth+1))return false;
    lo[bj]=bp+1;return tree(s,lo,hi,depth+1);
}
unsigned perm(unsigned s,int g){
    unsigned x=0;while(s){int j=__builtin_ctz(s);x|=1u<<G[g][j];s&=s-1;}return x;
}
int main(){
    for(int i=0;i<M;i++)for(int j=0;j<N;j++)if(A[i][j]){
        auto &r=rows[i];int t=r.n++;r.j[t]=j;r.c[t]=A[i][j];(A[i][j]>0?r.pos:r.neg)|=1u<<j;
    }
    for(int k: {4,5,6,7,21,20,8,19,9,18,10,17,11,16,12,15,13,14}){
        rleaf=bleaf=fleaf=openct=openweight=structct=structweight=0;maxnodes=openprinted=0;
        Z reps=0,weight=0;
        for(S=1;S<=ALL;S++)if(__builtin_popcount(S)==k){
            vector<int> stab;
            bool canon=true;
            for(int g=0;g<6;g++){unsigned a=perm(S,g);if(a<S){canon=false;break;}if(a==S)stab.push_back(g);}
            if(!canon)continue;
            int base[M];for(int i=0;i<M;i++)
                base[i]=__builtin_popcount(rows[i].pos&S)-__builtin_popcount(rows[i].neg&S);
            for(T=S;;T=(T-1)&S){
                int st=0;for(int g:stab){unsigned a=perm(T,g);if(a<T){st=-1;break;}st+=(a==T);}
                if(st>0){
                    if((reps&1023)==0&&sec()>240){
                        printf("PARTIAL k=%d reps=%lld weighted=%lld structural=%lld structural_weight=%lld unresolved_weight=%lld leaves=%lld,%lld,%lld\n",
                               k,reps,weight,structct,structweight,openweight,rleaf,bleaf,fleaf);return 0;
                    }
                    reps++;weight+=6/st;Iv s;
                    // In the two indicator directions of the colors, tight
                    // rows must span at least two lines, else rank <21.
                    unsigned lines=0;
                    if(T&&T!=S)for(int i=0;i<M;i++){
                        int b=__builtin_popcount(rows[i].pos&T)-__builtin_popcount(rows[i].neg&T);
                        int a=base[i]-b,z=base[i]+b;
                        ar[i]=z;int rem=(z%3+3)%3;s[i]=(rem-z)/3;
                        if(!rem&&(a||b))lines|=1u<<(a==b?0:a==-2*b?1:2);
                    }
                    if(__builtin_popcount(lines)>=2&&rankfull(s,S)&&rankfull(s,ALL)){
                        structct++;structweight+=6/st;nodes=0;
                        Xv lo,hi;lo.fill(-INF);hi.fill(INF);
                        if(!tree(s,lo,hi,0)){
                            if(openct<2)printf("OPEN k=%d support=%u twos=%u nodes=%d\n",k,S,T,nodes);
                            openct++;openweight+=6/st;
                        }
                        maxnodes=max(maxnodes,nodes);
                    }
                }
                if(!T)break;
            }
        }
        printf("COMPLETE k=%d reps=%lld masks=%lld structural_reps=%lld structural_masks=%lld open_reps=%lld open_masks=%lld leaves(rank,cycle,four)=%lld,%lld,%lld max_tree=%d elapsed=%.2f\n",
               k,reps,weight,structct,structweight,openct,openweight,rleaf,bleaf,fleaf,maxnodes,sec());fflush(stdout);
    }
}
'''.replace('@A',init(A)).replace('@G',init(G)).replace('@Q',init(Q))
with tempfile.TemporaryDirectory(prefix='hive_q_') as tmp:
    exe = str(Path(tmp)/'run')
    cc = shutil.which('g++') or shutil.which('clang++')
    b = subprocess.run([cc,'-x','c++','-','-std=c++17','-O3','-march=native','-o',exe],
                       input=src,text=True,capture_output=True,timeout=35)
    if b.returncode:
        print(b.stderr[:3000])
    else:
        subprocess.run([exe],check=True,timeout=255)
```
