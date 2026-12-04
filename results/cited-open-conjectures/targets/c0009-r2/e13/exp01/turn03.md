```python
from itertools import combinations
from pathlib import Path
import tempfile, subprocess, shutil
import networkx as nx

G = nx.from_graph6_bytes(b"GhI[aS")
B = [[int(G.has_edge(i,j)) for j in range(8)] for i in range(8)]

# Search all seed projections jointly, assigning the two outer ends inward.
# For the corner rectangle (left prefix x right suffix), propagate UPPER
# rank bounds backwards. On a red ij the two outgoing caps are
# min(U,V-1), min(V,U-1); their total decreases by 2+max(0,abs(U-V)-1).
# Forward ranks are exact within each end. These three disjoint regions
# can charge the same global slack 10: telescope on the remaining cells.
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;
using C=chrono::steady_clock;
int B[8][8],M[8],tot[32],qs[8][32],nq[8],mq;
long long nodes,attempt,cb,cf,cc,cd,cs,ce,closed,hist[33];
C::time_point t0;
struct Stop{};struct Found{};
struct End {
    int w[17],rank[17],cap[17],used[17][32];
};
struct State {End e[2];int rem[8],cost;};
State st[33];
int kprof,root1,root2;
string ans;

bool push(int n,int side,int c){
    int a=(n+(side==0))/2, b=n-a;
    State &s=st[n], &v=st[n+1];
    // Both end lists run outside-to-inside.
    End &A=s.e[side], &D=s.e[side^1];
    End &F=v.e[side], &H=v.e[side^1];
    int cost=s.cost, y=1;
    for(int i=a-1;i>=0;--i){
        int x=A.rank[i];
        if(!B[A.w[i]][c]){
            if(x==13||y==13){++cf;return false;}
            cost+=max(0,abs(x-y)-1);
            F.rank[i]=max(x,1+y);y=max(y,1+x);
        }else F.rank[i]=x;
    }
    cost+=min(13,a+1)-y;
    if(cost>10){++cb;return false;}
    F.rank[a]=1;
    int u=min(13,32-a);
    for(int j=0;j<b;++j){
        int h=D.cap[j],p=u,q=h;
        if(!B[c][D.w[j]]){
            cost+=max(0,abs(u-h)-1);
            p=min(u,h-1);q=min(h,u-1);
        }
        int len=31-a-j;
        cost+=max(0,p-len)+max(0,q-len);
        u=min(p,len);H.cap[j]=min(q,len);
        if(H.cap[j]<D.rank[j]||u<1){++cc;return false;}
    }
    if(cost>10){++cb;return false;}
    F.cap[a]=u;
    for(int i=0;i<a;++i){
        F.cap[i]=A.cap[i];
        if(F.rank[i]>F.cap[i]){++cc;return false;}
    }
    copy(A.w,A.w+a,F.w);F.w[a]=c;
    copy(D.w,D.w+b,H.w);copy(D.rank,D.rank+b,H.rank);
    copy(s.rem,s.rem+8,v.rem);--v.rem[c];
    // used[d][q] is the number from clique q in the first d letters.
    for(int d=0;d<=a;++d)copy(A.used[d],A.used[d]+mq,F.used[d]);
    for(int d=0;d<=b;++d)copy(D.used[d],D.used[d]+mq,H.used[d]);
    copy(A.used[a],A.used[a]+mq,F.used[a+1]);
    for(int h=0;h<nq[c];++h)++F.used[a+1][qs[c][h]];
    int reds[8];
    for(int i=0;i<8;++i){
        int t=0;for(int z=0;z<8;++z)if(!B[i][z])t+=v.rem[z];
        reds[i]=t;
    }
    int slack=10-cost;
    for(int d=0;d<2;++d){
        End &E=d?H:F;
        int l=d?b:a+1;
        const int* opp=d?F.used[a+1]:H.used[b];
        for(int i=0;i<l;++i){
            int z=E.w[i],cap=E.cap[i];
            for(int j=0;j<nq[z];++j){
                int q=qs[z][j];
                // Any clique in this interval containing its outer endpoint
                // gives a red path starting there, in either end's convention.
                if(tot[q]-opp[q]-E.used[i][q]>cap){++cd;return false;}
            }
            // Only red edges to the middle can fill this remaining rank gap.
            // Each gives <=2+its excess, and each touches only one fixed end.
            slack-=max(0,cap-E.rank[i]-2*reds[z]);
        }
    }
    if(slack<0){++cs;return false;}
    v.cost=cost;return true;
}
void dfs(int n,int cmp){
    ++nodes;++hist[n];
    if((nodes&32767)==0 && chrono::duration<double>(C::now()-t0).count()>230)throw Stop();
    auto &s=st[n];
    if(n==32){
        string z;for(int i=0;i<16;++i)z+=char('0'+s.e[0].w[i]);
        for(int i=15;i>=0;--i)z+=char('0'+s.e[1].w[i]);
        ans=z;throw Found();
    }
    int side=n%2;
    for(int c=0;c<8;++c)if(s.rem[c]){
        if(n==0 && c!=root1)continue;
        if(n==1 && c!=root2)continue;
        int cp=cmp;
        if(side && !cmp){
            int v=s.e[0].w[n/2];
            if(v>c)continue;
            cp=(v<c);
        }
        ++attempt;
        if(push(n,side,c))dfs(n+1,cp);
    }
}
int main(){
    for(auto &r:B)for(auto &x:r)cin>>x;
    int qm[32];
    for(int m=1;m<256;++m){
        bool ok=true;
        for(int i=0;i<8;++i)if(m>>i&1)
            for(int j=0;j<i;++j)if((m>>j&1)&&B[i][j])ok=false;
        if(!ok)continue;
        for(int i=0;i<8;++i)if(!(m>>i&1)){
            bool can=true;
            for(int j=0;j<8;++j)if((m>>j&1)&&B[i][j])can=false;
            if(can)ok=false;
        }
        if(ok){qm[mq]=m;for(int i=0;i<8;++i)if(m>>i&1)qs[i][nq[i]++]=mq;++mq;}
    }
    t0=C::now();
    try{
        for(kprof=3;kprof<=4;++kprof){
            int m[]={5,5,5,5,2,kprof,8-kprof,2};
            copy(m,m+8,st[0].rem);
            for(int i=0;i<mq;++i){
                tot[i]=0;for(int j=0;j<8;++j)if(qm[i]>>j&1)tot[i]+=m[j];
            }
            for(root1=0;root1<8;++root1)for(root2=root1;root2<8;++root2){
                dfs(0,0);++closed;
                cout<<"closed "<<kprof<<" "<<root1<<root2<<" cumulative_nodes "<<nodes<<endl;
            }
        }
    }catch(const Stop&){cout<<"CUTOFF "<<kprof<<" "<<root1<<root2<<endl;}
    catch(const Found&){cout<<"WITNESS "<<ans<<endl;}
    cout<<"completed_endpoint_pairs "<<closed<<"/72 nodes "<<nodes<<" trials "<<attempt
        <<" budget "<<cb<<" rank "<<cf<<" endpoint_cap "<<cc<<" clique "<<cd
        <<" unused_capacity "<<cs<<endl;
    cout<<"depth";for(long long h:hist)cout<<" "<<h;cout<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'q.cc').write_text(src)
    subprocess.run([shutil.which('c++') or 'g++','-O3','-std=c++17',str(p/'q.cc'),
                    '-o',str(p/'q')],check=True,timeout=30)
    res=subprocess.run([str(p/'q')],input=' '.join(str(x) for r in B for x in r),
                       text=True,capture_output=True,check=True,timeout=250)
    print(res.stdout,end='')
    for l in res.stdout.splitlines():
        if l.startswith('WITNESS '):
            w=list(map(int,l.split()[1]));n=len(w);k=w.count(5)
            assert k in (3,4) and [w.count(i) for i in range(8)]==[5,5,5,5,2,k,8-k,2]
            lo=[[1]*n for _ in w];hi=[[1]*n for _ in w]
            for d in range(1,n):
                for i in range(n-d):
                    j=i+d
                    lo[i][j]=max((1+hi[i+1][h] for h in range(i+1,j+1) if not B[w[i]][w[h]]),default=1)
                    hi[i][j]=max((1+lo[h][j-1] for h in range(i,j) if not B[w[h]][w[j]]),default=1)
            rr=max(map(max,lo)),max(map(max,hi))
            ts=sum(B[a][b]*B[b][c]*B[c][a] for a,b,c in combinations(w,3))
            print("independent least/greatest ranks",rr,"blue triangles",ts,"/4960")
            assert max(rr)<=13 and ts==0
```
