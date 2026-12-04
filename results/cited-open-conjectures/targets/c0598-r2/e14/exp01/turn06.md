```python
import subprocess, tempfile
from pathlib import Path
import networkx as nx

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
using P=array<int,7>;
int G[16],K[7],n,id,F[4],permuteMask[5040][128],nsym,rel[128][128];
vector<int> T;
long long cnt[6],total[6],done,connectedDone,cycleDone;
int cyc,conn;
auto started=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-started).count();}
int pc(int m){return __builtin_popcount((unsigned)m);}
int lo(int m){return __builtin_ctz((unsigned)m);}
void push(int s){
    for(int q=s;q;q&=q-1)G[lo(q)]|=1<<n;
    G[n++]=s;
}
void pop(){
    --n;
    for(int q=G[n];q;q&=q-1)G[lo(q)]^=1<<n;
}
int comp(int s){
    int seen=s&-s,todo=seen;
    while(todo){int x=lo(todo);todo&=todo-1;int a=s&G[x]&~seen;todo|=a;seen|=a;}
    return seen;
}
bool hard(int s){
    // Strip dominated vertices and ignore singleton components.
    while(pc(s)>=4){
        int q=s;
        while(q){
            int x=lo(q),a=G[x]&s;q&=q-1;
            if(!a){s^=1<<x;continue;}
            for(int b=a;b;b&=b-1){int y=lo(b);
                if(!(a&~(G[y]|1<<y))){s^=1<<x;goto again;}
            }
        }
        return s!=0;
        again:;
    }
    return false;
}
bool path(int x,int avail,int left){
    int q=G[x]&avail;
    if(left==2)return q!=0;
    for(;q;q&=q-1){int y=lo(q);if(path(y,avail&~G[x]&~(1<<y),left-1))return true;}
    return false;
}
bool p6(){int V=(1<<n)-1;for(int x=0;x<n;x++)if(path(x,V^(1<<x),6))return true;return false;}
int bad(int test,bool stop=false){
    int fail=0,V=(1<<n)-1;
    for(int q=test;q;q&=q-1){int x=lo(q);if(!hard(V&~(G[x]|1<<x))){
        fail|=1<<x;if(stop)break;
    }}
    return fail;
}
bool resist(int Q){
    int W[15][15],R[15][15],tmp[15][15],N[15];
    for(int i=0;i<n;i++)N[i]=G[i]|1<<i;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(!(W[i][j]=Q&~(N[i]|N[j])))return false;
    while(true){
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            int t=W[i][j],a=t;for(;t;t&=t-1)a|=G[lo(t)];
            R[i][j]=R[j][i]=a&Q;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int m=Q;for(int q=N[i];q&&m;q&=q-1)m&=R[lo(q)][j];tmp[i][j]=m;
        }
        bool stable=true;
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            int m=W[i][j];
            for(int q=N[j];q&&m;q&=q-1)m&=tmp[i][lo(q)];
            if(!m)return false;
            stable&=(m==W[i][j]);W[i][j]=W[j][i]=m;
        }
        if(stable)return true;
    }
}
bool canon(int k){
    for(int d=1;d<nsym;d++){
        int Z[4];for(int i=0;i<k;i++)Z[i]=permuteMask[d][F[i]];
        sort(Z,Z+k);
        if(lexicographical_compare(Z,Z+k,F,F+k))return false;
    }
    return true;
}
void entrance(){
    const int Q=(1<<n)-1,base=n;
    int saturated=0;
    for(int j=0;j<n;j++)if(pc(G[j])==7)saturated|=1<<j;
    int survived=0;
    for(int u:T)for(int b=0;b<16;b++){
        int t=u|(b<<8);
        if((saturated&t)||pc(t)>6)continue;
        push(t);push(1<<base);
        if(!p6()){
            ++cnt[3];
            if(resist(Q)){++cnt[4];++survived;}
        }
        pop();pop();
    }
    if(survived){
        ++cnt[5];
        if(cnt[5]<=3)printf("nonempty entrance survives atlas %d footprints %d %d %d %d inside %d,%d,%d,%d remainingRows %d\n",
            id,F[0],F[1],F[2],F[3],G[8]>>8,G[9]>>8,G[10]>>8,G[11]>>8,survived);
    }
}
int legalEdges(int k,int t,int& forced){
    int opt=0;forced=0;
    for(int j=0;j<k;j++){
        int r=rel[t][F[j]];
        if(!r)return -1;
        if(r==2)forced|=1<<j;
        if(r==3)opt|=1<<j;
    }
    return opt;
}
void gen(int k,int start,int inherited){
    int V=(1<<n)-1,cap=0;
    for(int i=0;i<n;i++)if(pc(G[i])>=7)cap|=1<<i;
    int forbid=cap;
    if(k==3){
        // A bad guard must miss the fourth petal: its residual cannot
        // change if it sees the new vertex.
        forbid|=inherited;
        if(forbid&128)return;
        forbid|=bad(V&~(forbid|128));
    }
    for(int z=start;z<(int)T.size();z++){
        int t=T[z];if(t&forbid)continue;
        int need,opt=legalEdges(k,t,need);
        if(opt<0||((need<<8)&forbid))continue;
        opt&=~(forbid>>8);
        F[k]=t;if(k<3&&!canon(k+1))continue;
        for(int a=opt;;a=(a-1)&opt){
            int s=t|128|((a|need)<<8);
            if(pc(s)<=7){
                push(s);
                if(k==3){
                    int U=(1<<n)-1;
                    // Guards in s keep the same residual; all passed above.
                    if(!bad(U&~s,true)&&comp(U)==U&&canon(4)){
                        ++cnt[0];
                        if(!p6()){
                            ++cnt[1];
                            if(resist(U)){++cnt[2];entrance();}
                        }
                    }
                }else if(k<2||!p6()){
                    int keep=(k==2?inherited&s:0);
                    if(k==1)keep=bad((1<<n)-1);
                    gen(k+1,z,keep);
                }
                pop();
            }
            if(!a)break;
        }
    }
}
void solve(){
    nsym=0;P p={0,1,2,3,4,5,6};
    do{
        bool ok=true;
        for(int i=0;i<7&&ok;i++)for(int j=0;j<i;j++)
            if(((K[i]>>j)^(K[p[i]]>>p[j]))&1){ok=false;break;}
        if(ok){int*r=permuteMask[nsym++];r[0]=0;
            for(int t=1;t<128;t++)r[t]=r[t&(t-1)]|1<<p[lo(t)];}
    }while(next_permutation(p.begin(),p.end()));
    push(0);T.clear();
    for(int t=1;t<127;t++){push(128|t);if(!p6())T.push_back(t);pop();}
    for(int t:T){
        push(128|t);
        for(int u:T)if(u>=t){
            int r=0;
            for(int b=0;b<2;b++){push(128|u|(b<<8));if(!p6())r|=1<<b;pop();}
            rel[u][t]=rel[t][u]=r;
        }
        pop();
    }
    fill(cnt,cnt+6,0);gen(0,0,0);
    for(int i=0;i<6;i++)total[i]+=cnt[i];
    ++done;connectedDone+=conn;cycleDone+=cyc;
    if(cyc||done%25==0||cnt[5]){
        printf("atlas %d coresDone %lld seconds %.1f cumulative [allGuards,P6free,resistant,nonemptyPathRows,nonemptyEvadingRows,extendibleHalves]",id,done,sec());
        for(auto c:total)printf(" %lld",c);puts("");fflush(stdout);
    }
}
int main(){
    while(scanf("%d%d%d",&id,&cyc,&conn)==3){
        for(int i=0;i<7;i++)if(scanf("%d",K+i)!=1)return 1;
        n=7;copy(K,K+7,G);
        if(!hard(127)||p6())continue;
        if(sec()>235){printf("first untested eligible atlas %d\n",id);break;}
        solve();
    }
    printf("FINAL eligible cores=%lld, of which connected=%lld and contain C6=%lld; totals",done,connectedDone,cycleDone);
    for(auto c:total)printf(" %lld",c);puts("");
}
'''
atlas=nx.graph_atlas_g()
entries=[]
for i,g in enumerate(atlas):
    if len(g)!=7:continue
    cyc=any(len(q)==6 and all(v==2 for _,v in q.degree()) and nx.is_connected(q)
            for x in g for q in [g.subgraph(set(g)-{x})])
    con=nx.is_connected(g)
    entries.append(((not cyc,con,i),f'{i} {int(cyc)} {int(con)} '+' '.join(str(sum(1<<v for v in g[j])) for j in range(7))))
inp='\n'.join(s for _,s in sorted(entries))+'\n'
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'q.cpp';p.write_text(src);exe=Path(d)/'q'
    subprocess.run(['c++','-std=c++17','-O3',str(p),'-o',str(exe)],check=True)
    subprocess.run([str(exe)],input=inp,text=True,check=True)
```
