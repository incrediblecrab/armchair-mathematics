```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return tuple(z | (((m>>i)&1)<<len(A)) for i,z in enumerate(A))+(m,)

def components(A):
    left=(1<<len(A))-1
    while left:
        C=q=left&-left
        while q:
            t=0
            for i in bits(q): t|=A[i]
            q=t&~C
            C|=q
        yield C
        left &= ~C

def p6(A):
    def dfs(v,U,k):
        q=A[v]&U
        return bool(q) if k==5 else any(dfs(i,U&~A[v],k+1) for i in bits(q))
    return any(dfs(i,((1<<len(A))-1)^(1<<i),1) for i in range(len(A)))

def win1(A,B):
    N=[z|1<<i for i,z in enumerate(A)]
    W=[z&B for z in N]
    while B not in W:
        T=[sum(1<<r for r in bits(B) if not (N[r]&B&~w)) for w in W]
        U=W.copy()
        for i,z in enumerate(N):
            for j in bits(z): U[i]|=T[j]
        if U==W: return False
        W=U
    return True

# In an interval of completions [L,H], give the cops only L-edges
# and the robber all H-edges. A winning start excludes the whole interval.
# Mobile cops may use x; g stays fixed, so the robber stays in R=0..12.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
#include <map>
using namespace std;
using A=array<int,15>;
int D[5],opt[32][32],m[8],B;
const int R=8191;
int pc(int z){return __builtin_popcount((unsigned)z);}
int ix(int z){return __builtin_ctz((unsigned)z);}
void edge(A &a,int i,int j){a[i]|=1<<j; a[j]|=1<<i;}
bool win(const A& l,const A& h){
    int w[14][14],after[14][14],half[14][14],N[14],H[13];
    for(int i=0;i<14;i++) N[i]=(l[i]|(1<<i))&16383;
    for(int i=0;i<13;i++) H[i]=(h[i]|(1<<i))&R;
    for(int i=0;i<14;i++)for(int j=0;j<14;j++){
        w[i][j]=(N[i]|N[j])&R;
        if(w[i][j]==R) return true;
    }
    while(true){
        for(int i=0;i<14;i++)for(int j=i;j<14;j++){
            int lost=R^w[i][j],bad=0;
            for(int z=lost;z;z&=z-1) bad|=H[ix(z)];
            after[i][j]=after[j][i]=R^bad;
        }
        for(int i=0;i<14;i++)for(int j=0;j<14;j++){
            int t=0;
            for(int z=N[i];z;z&=z-1)t|=after[ix(z)][j];
            half[i][j]=t;
        }
        bool change=false;
        for(int i=0;i<14;i++)for(int j=i;j<14;j++){
            int t=w[i][j];
            for(int z=N[j];z;z&=z-1)t|=half[i][ix(z)];
            if(t==R)return true;
            change|=t!=w[i][j];
            w[i][j]=w[j][i]=t;
        }
        if(!change)return false;
    }
}
// Return an actual chordless path in the lower graph. If even one
// of its chords is not fixed, the path can be cut by requiring a chord.
bool path(const A& a,int *p,int k,int available){
    if(k==6)return true;
    int v=p[k-1],z=a[v]&available;
    for(;z;z&=z-1){
        p[k]=ix(z);
        if(path(a,p,k+1,available&~a[v])) return true;
    }
    return false;
}
bool connected(const A& h){
    int c=1,q=1;
    while(q){
        int n=0;for(int z=q;z;z&=z-1)n|=h[ix(z)];
        q=n&R&~c;c|=q;
    }
    return c==R;
}
struct Search{
    long nodes=0,limit;
    A witness{};
    // 0 excluded, 1 explicit survivor, 2 unfinished
    int run(A l,A h){
        if(++nodes>limit)return 2;
        for(int i=0;i<13;i++){
            int d=pc(l[i]&R);
            if(d>8)return 0;
            if(d==8){
                int f=(h[i]^l[i])&R;
                for(;f;f&=f-1){
                    int j=ix(f);h[i]&=~(1<<j);h[j]&=~(1<<i);
                }
            }
        }
        if(!connected(h)||win(l,h))return 0;
        int p[6],u=-1,v=-1;
        for(int i=0;i<15;i++){
            p[0]=i;
            if(!path(l,p,1,32767^(1<<i)))continue;
            for(int a=0;a<6;a++)for(int b=a+2;b<6;b++){
                int s=p[a],t=p[b];if(h[s]&(1<<t)){u=s;v=t;}
            }
            if(u<0)return 0;
            break;
        }
        if(u<0){
            if(connected(l)&&!win(l,l)){witness=l;return 1;}
            int score=-1;
            for(int i=5;i<13;i++)for(int z=h[i]&~l[i];z;z&=z-1){
                int j=ix(z); if(j<=i)continue;
                int s=pc(m[i-5]^m[j-5])+pc(l[i]&R)+pc(l[j]&R);
                if(s>score){score=s;u=i;v=j;}
            }
            if(u<0)return 0;
        }
        A present=l;edge(present,u,v);
        int a=run(present,h);if(a)return a;
        h[u]&=~(1<<v);h[v]&=~(1<<u);
        return run(l,h);
    }
};
int main(){
    int tests;scanf("%d",&tests);
    for(int c=0;c<tests;c++){
        for(int&i:D)scanf("%d",&i);
        int nt;scanf("%d",&nt);vector<int>T(nt);for(int &z:T)scanf("%d",&z);
        for(int a:T)for(int b:T)scanf("%d",&opt[a][b]);
        int nr;scanf("%d",&nr);
        long rootwin=0,resolved=0,unfinished=0,found=0,nodes=0;
        map<int,int>freehist; bool printed=false;
        for(int k=0;k<nr;k++){
            for(int&i:m)scanf("%d",&i);
            A l{},h{};
            for(int i=0;i<5;i++)l[i]=D[i];
            edge(l,13,14);
            for(int i=0;i<8;i++){
                edge(l,i+5,13);
                for(int z=m[i];z;z&=z-1)edge(l,i+5,ix(z));
            }
            h=l;int f=0;
            for(int i=0;i<8;i++)for(int j=0;j<i;j++){
                int o=opt[m[i]][m[j]];
                if(o&2)edge(h,i+5,j+5);
                if(o==2)edge(l,i+5,j+5);
                f+=o==3;
            }
            if(win(l,h)){rootwin++;continue;}
            freehist[f]++;
            // Bound total recursion per five-vertex base, but still
            // perform the root fixed point on every orbit.
            if(nodes>=150000){unfinished++;continue;}
            Search s;s.limit=2000;
            int ans=s.run(l,h);nodes+=s.nodes;
            if(ans==0)resolved++;
            else if(ans==2)unfinished++;
            else{
                found++;
                if(!printed){
                    printf("D-case %d example resistant SINGLE-entrance R adjacency masks:",c);
                    for(int i=0;i<13;i++)printf(" %d",s.witness[i]&R);
                    printf("; x-mask=8160\n");printed=true;
                }
            }
        }
        printf("case %d orbits %d root-wins %ld branch-exclusions %ld resistant-single-entrance-orbits-found %ld unfinished %ld nodes %ld; root-undecided histogram free-edges:",c,nr,rootwin,resolved,found,unfinished,nodes);
        for(auto kv:freehist)printf(" %d:%d",kv.first,kv.second);
        puts("");fflush(stdout);
    }
}
'''
with TemporaryDirectory() as td:
    src=Path(td)/"test.cpp"; exe=Path(td)/"test"
    src.write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    records=[]
    for G in nx.graph_atlas_g():
        if len(G)!=5:continue
        D=tuple(sum(1<<j for j in G[i]) for i in range(5))
        CC=list(components(D))
        hard=[C for C in CC if not win1(D,C)]
        if not hard:continue
        B,=hard
        base=add(add(D,0),1<<5)
        T=[m for m in range(32) if not p6(A:=add(base,m|64)) and not win1(A,B)]
        P={}
        for a,b in combinations_with_replacement(T,2):
            o=0
            for e in (0,1):
                A=add(add(base,a|64),b|64|(e<<7))
                if not p6(A) and not win1(A,B):o|=1<<e
            P[a,b]=P[b,a]=o
        autos=[p for p in permutations(range(5)) if all(
            ((D[i]>>j)^(D[p[i]]>>p[j]))&1==0 for i,j in combinations(range(5),2))]
        acts=[dict(zip(T,im)) for im in {tuple(sum(1<<p[j] for j in bits(t)) for t in T) for p in autos}]
        cap=[8-z.bit_count() for z in D]
        reps=[]
        for M in combinations_with_replacement(T,8):
            cov=0
            for m in M:cov|=m
            if any(not C&cov for C in CC):continue
            if any(sum(m>>j&1 for m in M)>cap[j] for j in range(5)):continue
            if any(tuple(sorted(a[t] for t in M))<M for a in acts):continue
            if any(not P[a,b] for a,b in combinations(M,2)):continue
            if any(a.bit_count()+sum(P[a,b]==2 for k,b in enumerate(M) if k!=i)>8 for i,a in enumerate(M)):continue
            reps.append(M)
        print("D-case",len(records),"D",D,"orbit inputs",len(reps),flush=True)
        records.append([*D,len(T),*T,*(P[a,b] for a in T for b in T),len(reps),*(m for M in reps for m in M)])
    data=str(len(records))+"\n"+"\n".join(" ".join(map(str,row)) for row in records)
    subprocess.run([str(exe)],input=data,text=True,check=True)
```
