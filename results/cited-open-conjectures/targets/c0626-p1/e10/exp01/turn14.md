```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# The four remaining dimension-six quotient profiles, sorted without
# heights, are 266, 356, 455, 446. Every one requires two different
# fibers of sizes at least four and five. Multiple-of-three selections
# are invariant under independent translations of those two fibers.
#
# Normalize a marked quartet to sum zero. Its four triple sums P are
# distinct, nonzero, sum to zero, and its four points are exactly -P.
# With two quartets P,Q, require every p, q and p+q to miss its core
# layer. Enumerate all fifth and sixth points in the second fiber.
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
constexpr int N=729,L=12;
struct Bits{uint64_t w[L]{};};
int ad[N][N],ng[N],e,root[N],ok[5][N],P[4],Q[4],witness[10];
Bits allowed[5][N];
unsigned long long n4,n44,n45,n46,n55,n56;
inline void put(Bits& b,int x){b.w[x/64]|=1ULL<<(x%64);}
inline bool has(const Bits& b,int x){return (b.w[x/64]>>(x%64))&1;}
inline void meet(Bits& a,const Bits& b){for(int i=0;i<L;i++)a.w[i]&=b.w[i];}
inline int pop(Bits& b){
 for(int i=0;i<L;i++)if(b.w[i]){int k=__builtin_ctzll(b.w[i]);b.w[i]&=b.w[i]-1;return 64*i+k;}
 return -1;
}
std::vector<int> fifth(const int* q,const Bits& D,const std::vector<int>& vals){
 // z forms six new triples z-q_i-q_j, all of which must belong to D.
 int t[6],n=0;
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)t[n++]=ad[q[i]][q[j]];
 std::vector<int> good;
 for(int a:vals){
    int z=ad[a][t[0]];bool yes=true;
    for(int i=0;i<4;i++)if(z==ng[q[i]])yes=false;
    for(int i=1;i<6 && yes;i++)if(!has(D,ad[z][ng[t[i]]]))yes=false;
    if(yes)good.push_back(z);
 }
 return good;
}
std::vector<int> items(Bits a){
 std::vector<int> v;int x;while((x=pop(a))>=0)v.push_back(x);return v;
}
void test4(){
 ++n4;
 Bits D=allowed[1][0];
 for(int p:P)meet(D,allowed[2][p]);
 auto vals=items(D);
 int n=vals.size(); if(n<4)return;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
    int t=ng[ad[ad[vals[i]][vals[j]]][vals[k]]];
    if(t<=vals[i] || !has(D,t))continue;
    Q[0]=vals[k];Q[1]=vals[j];Q[2]=vals[i];Q[3]=t;
    ++n44;
    auto Z=fifth(Q,D,vals);
    if(Z.empty())continue;
    n45+=Z.size();
    Bits E0=allowed[1][0];
    for(int q:Q)meet(E0,allowed[2][q]);
    for(unsigned a=0;a<Z.size();a++){
        int z=Z[a];
        Bits E=E0;
        for(int i=0;i<4;i++)for(int j=0;j<i;j++)
            meet(E,allowed[2][ad[z][ng[ad[Q[i]][Q[j]]]]]);
        auto F=fifth(P,E,items(E));n55+=F.size();
        for(unsigned b=a+1;b<Z.size();b++){
            int y=Z[b],s=ad[z][y];bool yes=ok[2][s];
            for(int p:P)if(!ok[3][ad[p][s]])yes=false;
            for(int q:Q)if(!has(D,ad[s][ng[q]]))yes=false;
            if(!yes)continue;
            if(!n46){std::copy(P,P+4,witness);std::copy(Q,Q+4,witness+4);
                      witness[8]=z;witness[9]=y;}
            ++n46;
            // P's new triples must also be compatible with the extra
            // ten triples involving y, and the six-sum of this fiber.
            Bits E6=E;meet(E6,allowed[3][s]);
            for(int i=0;i<4;i++)for(int j=0;j<i;j++)
                meet(E6,allowed[2][ad[y][ng[ad[Q[i]][Q[j]]]]]);
            for(int q:Q)meet(E6,allowed[2][ad[s][ng[q]]]);
            for(int f:F){
                bool keep=true;
                for(int i=0;i<4;i++)for(int j=0;j<i;j++)
                    if(!has(E6,ad[f][ng[ad[P[i]][P[j]]]]))keep=false;
                if(keep)++n56;
            }
        }
    }
 }
}
int main(){
 for(int x=0;x<N;x++)for(int y=0;y<N;y++){
    int a=x,b=y,s=0;
    for(int p=1;p<N;p*=3){s+=(a%3+b%3)%3*p;a/=3;b/=3;}ad[x][y]=s;
 }
 for(int x=0;x<N;x++)ng[x]=ad[x][x];
 while(scanf("%d",&e)==1){
    for(int k=1;k<=4;k++)for(int& x:ok[k])if(scanf("%d",&x)!=1)return 2;
    for(int& x:root)if(scanf("%d",&x)!=1)return 2;
    ok[1][0]=0; // a zero triple of distinct singleton values violates cap
    for(int k=1;k<=4;k++)for(int x=0;x<N;x++){
        allowed[k][x]={};
        for(int y=0;y<N;y++)if(ok[k][ad[x][y]])put(allowed[k][x],y);
    }
    n4=n44=n45=n46=n55=n56=0;
    auto v=items(allowed[1][0]);int n=v.size();
    for(int i=0;i<n;i++)if(root[v[i]])for(int j=i+1;j<n;j++)
    for(int k=j+1;k<n;k++){
        int t=ng[ad[ad[v[i]][v[j]]][v[k]]];
        if(t<=v[k] || !ok[1][t])continue;
        P[0]=v[i];P[1]=v[j];P[2]=v[k];P[3]=t;test4();
    }
    printf("extra=%d Q4=%llu Q44=%llu Q45=%llu Q46=%llu Q55=%llu Q56=%llu",
           e,n4,n44,n45,n46,n55,n56);
    if(n46){printf(" witness=");for(int x:witness)printf("%d,",x);}
    puts("");fflush(stdout);
 }
}
'''
p=3**np.arange(6)
V=(np.arange(729)[:,None]//p%3).astype(np.int16)
neg=((-V)%3)@p
occ=np.array(list(it.product(range(3),repeat=8)),dtype=np.int16)
perm=np.array(list(it.permutations(range(8))),dtype=np.int16)
inputs=[]; table={}
for e in (368,121,80,41,13,4,0):
    U=V[list(p)+[0,e]]
    sums=((occ@U)%3)@p
    C=np.zeros((17,729),dtype=np.int64)
    np.add.at(C,(occ.sum(1),sums),2**(occ==1).sum(1))
    table[e]=C
    A=(U[perm[:,:6]]-U[perm[:,6],None,:])%3
    good=np.all(((V[e]@A+U[perm[:,6]])%3)==U[perm[:,7]],axis=1)
    root=np.ones(729,dtype=bool)
    for a in np.unique(A[good],axis=0):
        root &= np.arange(729)<=((V@a)%3)@p
    inputs.append(" ".join(map(str,[e,*((C[[12,9,6,3]][:,neg]==0).astype(int).ravel()),*root.astype(int)])))
with tempfile.TemporaryDirectory() as td:
    path=Path(td)/"quartet.cpp";exe=Path(td)/"quartet"
    path.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
    for inp in inputs:
        line=subprocess.check_output([str(exe)],input=inp,text=True).strip()
        print(line,flush=True)
        a=dict(s.split("=",1) for s in line.split())
        if "witness" in a:
            w=np.array([int(x) for x in a["witness"].strip(",").split(",")])
            X=neg[w[:4]].tolist()
            Y=neg[w[4:8]].tolist()+w[8:].tolist()
            assert len(set(X))==4 and len(set(Y))==6
            C=table[int(a["extra"])]
            for j,k in it.product((0,3),(0,3,6)):
                for I,J in it.product(it.combinations(X,j),it.combinations(Y,k)):
                    g=int(((-V[list(I+J)].sum(0))%3)@p)
                    assert C[15-j-k,g]==0
```
