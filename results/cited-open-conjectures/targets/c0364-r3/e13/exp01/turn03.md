```python
import itertools, subprocess, tempfile, shutil, os
from pathlib import Path

# Exhaust residue supports in increasing order. For fixed r the unknowns in
# the search tree are the INTEGRAL slacks s=RY, not the partitions. Hence a
# closed leaf covers all outer sizes. No LP infeasibility verdict is used.
n = 8
V = [(i,j) for i in range(9) for j in range(9-i)]
I = [v for v in V if min(*v,8-sum(v))>0]
directions = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(v):
    return {(v[0]+a,v[1]+b) for a,b in directions} & set(V)
edges, A = [], []
for v in V:
    for w in sorted(nbr(v)):
        common = nbr(v)&nbr(w)
        if v<w and len(common)==2:
            edges.append((v,w))
            A.append([int(p in (v,w))-int(p in common) for p in I])
eqs = []
for i,j in I:
    e = [edges.index(tuple(sorted(((i,j),(i+a,j+b))))) for a,b in directions]
    pairs = [(e[0],e[3]),(e[4],e[1]),(e[2],e[5])]
    for (a,c),(d,b) in itertools.combinations(pairs,2):
        eqs.append((a,b,c,d))  # s[a]+s[b]=s[c]+s[d]
perms = []
for p in itertools.permutations(range(3)):
    perms.append([I.index(tuple((i,j,8-i-j)[l] for l in p[:2])) for i,j in I])
def init(x):
    return '{'+','.join(init(t) if isinstance(t,(tuple,list)) else str(t) for t in x)+'}'
assert len(A)==84 and len(I)==21 and len(eqs)==63
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using Z=long long;
constexpr int N=21,M=84,P=2147483647,inf=100000000;
int A[M][N]=@A, Q[63][4]=@Q, G[6][N]=@G;
using Iv=array<int,M>; using Xv=array<int,N>;
using Clock=chrono::steady_clock;
auto beginrun=Clock::now();
double seconds(){return chrono::duration<double>(Clock::now()-beginrun).count();}
vector<pair<int,int>> terms[M];
Iv ar;
int inv(int v){
    if(v==1||v==P-1)return v;
    Z x=v,y=1;
    for(int e=P-2;e;e/=2,x=x*x%P)if(e&1)y=y*x%P;
    return y;
}
// Each full minor has |det|<=2^21<P; the same bound holds on a
// subset of k columns with 2^k. Hence modular deficiency is exact.
bool full(const Iv &L,unsigned cols){
    unsigned touched=0;
    int ct=0,need=__builtin_popcount(cols);
    for(int i=0;i<M;i++)if(3*L[i]+ar[i]==0){
        unsigned here=0;
        for(auto [j,c]:terms[i])here|=1u<<j;
        if(here&cols){touched|=here;ct++;}
    }
    if((touched&cols)!=cols || ct<need)return false;
    int B[N][N]={},rk=0;
    for(int i=0;i<M;i++)if(3*L[i]+ar[i]==0){
        int x[N]={};
        for(auto [j,c]:terms[i])if(cols>>j&1)x[j]=c==1?1:P-1;
        for(int p=0;p<N;p++)if(x[p]){
            if(!B[p][p]){
                int f=inv(x[p]);
                for(int j=p;j<N;j++)B[p][j]=Z(x[j])*f%P;
                if(++rk==need)return true;
                break;
            }
            int f=x[p];
            for(int j=p;j<N;j++)if(B[p][j]){
                x[j]-=int(Z(f)*B[p][j]%P);
                if(x[j]<0)x[j]+=P;
            }
        }
    }
    return false;
}

Z countRank,countFour,countBalance,countOpen,structural,structWeight,provedWeight;
int wcalls,wn,tnodes;
Xv witness[4];
// Every returned x is checked against all 84 inequalities. Failing to
// find four in this box is NOT used as an upper bound on the LR count.
void offsets(const Iv& L,Xv lo,Xv hi){
    if(wn>=4||++wcalls>2000)return;
    for(bool change=true;change;){
        change=false;
        for(int i=0;i<M;i++){
            int mx=L[i];
            for(auto [j,c]:terms[i])mx+=c>0?hi[j]:-lo[j];
            if(mx<0)return;
            for(auto [j,c]:terms[i]){
                if(c>0 && lo[j]<hi[j]-mx){lo[j]=hi[j]-mx;change=true;}
                if(c<0 && hi[j]>lo[j]+mx){hi[j]=lo[j]+mx;change=true;}
            }
        }
    }
    int t=-1;
    for(int j=0;j<N;j++)if(lo[j]<hi[j]&&(t<0||hi[j]-lo[j]<hi[t]-lo[t]))t=j;
    if(t<0){
        for(int i=0;i<M;i++){
            int z=L[i];for(auto [j,c]:terms[i])z+=c*lo[j];
            if(z<0)abort();
        }
        for(int i=0;i<wn;i++)if(witness[i]==lo)abort();
        witness[wn++]=lo;
        return;
    }
    int a=lo[t],b=hi[t];
    for(int v=a;v<=b&&wn<4&&wcalls<=2000;v++){
        lo[t]=hi[t]=v;offsets(L,lo,hi);
    }
}
int prop(Iv& L,Iv& U){
    for(int pass=0;pass<150;pass++){
        bool changed=false;
        for(auto &q:Q)for(int z=0;z<4;z+=2){
            int a=q[z],b=q[z+1],c=q[2-z],d=q[3-z];
            if(U[c]!=inf&&U[d]!=inf){
                int h=U[c]+U[d]-L[b];
                if(h<U[a]){U[a]=h;changed=true;}
                h=U[c]+U[d]-L[a];
                if(h<U[b]){U[b]=h;changed=true;}
            }
            if(U[b]!=inf){
                int h=L[c]+L[d]-U[b];
                if(h>L[a]){L[a]=h;changed=true;}
            }
            if(U[a]!=inf){
                int h=L[c]+L[d]-U[a];
                if(h>L[b]){L[b]=h;changed=true;}
            }
            if(L[a]>U[a]||L[b]>U[b])return -1;
            if(L[a]>10000||L[b]>10000)return 0;
        }
        if(!changed)return 1;
    }
    return 0;
}
int printOpen=0;
unsigned currentS,currentTwo;
bool tree(Iv L,Iv U,int depth){
    if(++tnodes>3500||depth>80||seconds()>242)return false;
    int pr=prop(L,U);
    if(pr<0){countBalance++;return true;}
    if(!pr)return false;
    if(!full(L,(1u<<N)-1)){countRank++;return true;}
    Xv lo,hi;lo.fill(-1);hi.fill(2);wn=wcalls=0;
    offsets(L,lo,hi);
    if(wn==4){countFour++;return true;}
    int best=-1000000,t=-1,jump=0;
    for(auto &q:Q)for(int z=0;z<4;z+=2){
        int a=q[z],b=q[z+1],c=q[2-z],d=q[3-z];
        int delta=L[c]+L[d]-L[a]-L[b];
        if(delta<=0)continue;
        int score=100*((3*L[a]+ar[a]==0)+(3*L[b]+ar[b]==0))
                  +10*((L[a]<2)+(L[b]<2))+min(delta,8);
        if(score>best){
            best=score;t=(3*L[a]+ar[a]<=3*L[b]+ar[b])?a:b;
            jump=(delta+1)/2;
        }
    }
    if(t<0){
        lo.fill(-3);hi.fill(4);wn=wcalls=0;offsets(L,lo,hi);
        if(wn==4){countFour++;return true;}
        if(printOpen++<2){
            printf("balanced node needs exhaustive fiber: support=%u twos=%u s=",currentS,currentTwo);
            for(int v:L)printf("%d,",v);
            printf(" box witnesses=%d\n",wn);fflush(stdout);
        }
        return false;
    }
    int pivot=L[t]+jump;
    Iv U0=U;
    U0[t]=min(U0[t],pivot-1);
    if(!tree(L,U0,depth+1))return false;
    L[t]=pivot;
    if(L[t]>U[t]){countBalance++;return true;}
    return tree(L,U,depth+1);
}
unsigned perm(unsigned s,int g){
    unsigned x=0;
    while(s){int j=__builtin_ctz(s);x|=1u<<G[g][j];s&=s-1;}
    return x;
}
int main(){
    for(int i=0;i<M;i++)for(int j=0;j<N;j++)if(A[i][j])terms[i].push_back({j,A[i][j]});
    for(int k=1;k<=21;k++){
        countRank=countFour=countBalance=countOpen=structural=structWeight=provedWeight=0;
        Z reps=0,weight=0;
        for(unsigned s=1;s<(1u<<N);s++)if(__builtin_popcount(s)==k){
            bool canon=true; vector<int> stabilizer;
            for(int g=0;g<6;g++){
                unsigned u=perm(s,g);
                if(u<s){canon=false;break;}
                if(u==s)stabilizer.push_back(g);
            }
            if(!canon)continue;
            for(unsigned two=s;;two=(two-1)&s){
                int stab=0;
                for(int g:stabilizer){
                    unsigned u=perm(two,g);
                    if(u<two){stab=-1;break;}
                    stab+=(u==two);
                }
                if(stab>0){
                    reps++;weight+=6/stab;
                    if(seconds()>240){
                        printf("PARTIAL k=%d reps=%lld weighted=%lld structural=%lld structural_weight=%lld four_leaves=%lld open_reps=%lld\n",
                               k,reps-1,weight-6/stab,structural,structWeight,countFour,countOpen);
                        return 0;
                    }
                    Iv L,U;U.fill(inf);
                    for(int i=0;i<M;i++){
                        int z=0;for(auto [j,c]:terms[i])if(s>>j&1)z+=c*(1+int(two>>j&1));
                        ar[i]=z;int rem=(z%3+3)%3;L[i]=(rem-z)/3;
                    }
                    if(full(L,s)&&full(L,(1u<<N)-1)){
                        structural++;structWeight+=6/stab;
                        tnodes=0;currentS=s;currentTwo=two;
                        if(tree(L,U,0))provedWeight+=6/stab;
                        else{
                            if(countOpen<2)printf("OPEN k=%d support=%u twos=%u visited_nodes=%d\n",k,s,two,tnodes);
                            countOpen++;
                        }
                    }
                }
                if(!two)break;
            }
        }
        printf("COMPLETE k=%d reps=%lld masks=%lld structural_reps=%lld structural_masks=%lld closed_structural_masks=%lld open_reps=%lld leaves(rank,balance,four)=(%lld,%lld,%lld) elapsed=%.2f\n",
               k,reps,weight,structural,structWeight,provedWeight,countOpen,countRank,countBalance,countFour,seconds());
        fflush(stdout);
    }
}
'''.replace('@A',init(A)).replace('@Q',init(eqs)).replace('@G',init(perms))
cxx = shutil.which('g++') or shutil.which('clang++')
if not cxx:
    print("C++ backend unavailable; no new strata checked")
else:
    with tempfile.TemporaryDirectory(prefix='hive3_') as tmp:
        exe = str(Path(tmp)/'run')
        build = subprocess.run([cxx,'-std=c++17','-O3','-x','c++','-','-o',exe],
                               input=src,text=True,capture_output=True,timeout=35)
        if build.returncode:
            print(build.stderr[:3000])
        else:
            subprocess.run([exe],check=True,timeout=251)
```
