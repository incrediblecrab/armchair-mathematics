```python
from itertools import product, combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import json, shutil, subprocess
import networkx as nx
import numpy as np

work = Path(mkdtemp(prefix="ref194-", dir="."))
print("Experiment directory:", work, flush=True)
cases = []
for g6 in ("G`UkbC", "J@JGirWwdE?"):
    G = nx.from_graph6_bytes(g6.encode())
    m = len(G)
    A = nx.to_numpy_array(G, nodelist=range(m), dtype=np.int16)
    cs = list(nx.find_cliques(nx.complement(G)))
    if m == 8:
        W = [(2,5,4,4,5,3,3,6), (2,5,4,5,5,3,3,5), (2,6,4,4,5,3,3,5)]
    else:
        # Bounds include every canonical profile printed in run 1.
        ranges = [(1,1),(1,4),(1,4),(1,6),(2,6),(5,6),
                  (5,6),(1,6),(1,5),(1,1),(1,6)]
        W = np.array(list(product(*(range(a,b+1) for a,b in ranges))), np.int16)
        W = W[W.sum(1) == 32]
        D = W @ A
        keep = (D.max(1) == 13) & ((W*D).sum(1) == 388)
        H = (D == 13).astype(np.int16)
        keep &= ((H@A)*H).sum(1) == 0
        for c in cs:
            keep &= W[:, c].sum(1) <= 13
        autom = [list(f[i] for i in range(m))
                 for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
        W = sorted({min(tuple(row[p].tolist()) for p in autom) for row in W[keep]})
    for w in W:
        assert sum(w) == 32 and np.array(w) @ A @ np.array(w) == 388
        cases.append(dict(g6=g6,w=w,adj=[sum(1<<j for j in G[i]) for i in range(m)],
                          cl=[sum(1<<j for j in c) for c in cs]))
assert len(cases) == 124
(work/"cases.json").write_text(json.dumps(cases))

# Grow the two ends of the order. The cross-rectangle DP counts inward red
# chains already traversed, while the two end-segment DPs count ordinary ranks.
# A chain ending at v can append every still-interior member of a red clique
# containing v, in either required orientation, whatever the interior order.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;
using clk=chrono::steady_clock;
int m,nc,adj[16],w[16],avail[16],cl[64],wt[64],C13[64],n13;
int seqv[2][34],cnt[2][34][64],members[16][64],nm[16];
int L[2][34][34],R[2][34][34],dl[34][34],dr[34][34];
int okgap[8192], allgap=(1<<14)-1;
long long visits,leaves,limit,pr[8],depths[34];
bool timed=false,found=false;
clk::time_point deadline;

bool local(int a,int b) {
    for(int h=0;h<n13;h++){
        int c=C13[h], mask=cl[c], maskL[16]={},maskR[16]={}, need[16]={};
        int l=0,r=0;
        for(int p=0;p<a;p++){
            int t=seqv[0][p];
            if(mask>>t&1)maskL[t]|=1<<l++;
            else need[t]|=1<<l;
        }
        for(int p=0;p<b;p++){
            int t=seqv[1][p];
            if(mask>>t&1)maskR[t]|=1<<(12-r++);
            else need[t]|=1<<(13-r);
        }
        int inner=((1<<(13-r))-1)^((1<<l)-1);
        int gaps=((1<<(14-r))-1)^((1<<l)-1);
        for(int t=0;t<m;t++)if(!(mask>>t&1)){
            int S=0,z=mask&adj[t];
            while(z){
                int j=__builtin_ctz((unsigned)z); z&=z-1;
                S|=maskL[j]|maskR[j];
                if(avail[j])S|=inner;
            }
            int ok=okgap[S];
            if((need[t]&~ok)||(avail[t] && !(gaps&ok)))return false;
        }
    }
    return true;
}
void solve(int a,int b,int fin,int fout){
    depths[a+b]++;
    if(a+b==32){
        assert(local(a,b)); leaves++;
        vector<int> v;
        for(int i=0;i<a;i++)v.push_back(seqv[0][i]);
        for(int i=b-1;i>=0;i--)v.push_back(seqv[1][i]);
        int l[32][32]={},r[32][32]={},ml=1,mr=1;
        for(int i=31;i>=0;i--){
            l[i][i]=r[i][i]=1;
            for(int j=i+1;j<32;j++){
                int x=r[i][j-1],y=l[i+1][j],red=!(adj[v[i]]>>v[j]&1);
                ml=max(ml,l[i][j]=red?max(y,1+x):y);
                mr=max(mr,r[i][j]=red?max(x,1+y):x);
            }
        }
        if(max(ml,mr)<=13){
            cout<<"WITNESS "<<ml<<" "<<mr;
            for(int t:v)cout<<" "<<t;
            cout<<endl;found=true;
        }
        return;
    }
    int s=a>b, k=s?b:a, h=s?a:b;
    for(int t=0;t<m;t++)if(avail[t]){
        if(b==0 && s==1 && t<seqv[0][0])continue; // reverse the entire order
        if(++visits>=limit || ((visits&8191)==0 && clk::now()>deadline)){timed=true;return;}
        int f=fin,g=fout;
        seqv[s][k]=t;
        L[s][k][k]=R[s][k][k]=1;
        bool bad=false;
        for(int i=k-1;i>=0;i--){
            int x=R[s][i][k-1],y=L[s][i+1][k];
            bool red=!(adj[t]>>seqv[s][i]&1);
            L[s][i][k]=red?max(y,x+1):y;
            R[s][i][k]=red?max(x,y+1):x;
            if(red)f+=max(0,abs(x-y)-1);
            if(max(L[s][i][k],R[s][i][k])>13)bad=true;
        }
        f+=min(13,k+1)-L[s][0][k];
        if(bad||f>8){pr[0]++;continue;}
        for(int c=0;c<nc;c++)cnt[s][k+1][c]=cnt[s][k][c]+(cl[c]>>t&1);
        for(int j=1;j<=h;j++){
            int I=s?j:k+1,J=s?k+1:j;
            int u=seqv[0][I-1],v=seqv[1][J-1];
            int x=dl[I][J-1],y=dr[I-1][J];
            bool red=!(adj[u]>>v&1);
            int P=dl[I][J]=red?max(x,1+y):x;
            int Q=dr[I][J]=red?max(y,1+x):y;
            if(red)g+=max(0,abs(x-y)-1);
            if(g>8){pr[1]++;bad=true;break;}
            for(int d=0;d<nm[u];d++){
                int c=members[u][d];
                if(P+wt[c]-cnt[0][I][c]-cnt[1][J][c]>13){bad=true;break;}
            }
            if(!bad)for(int d=0;d<nm[v];d++){
                int c=members[v][d];
                if(Q+wt[c]-cnt[0][I][c]-cnt[1][J][c]>13){bad=true;break;}
            }
            if(bad){pr[2]++;break;}
        }
        if(bad)continue;
        avail[t]--;
        int aa=a+!s,bb=b+s;
        if(local(aa,bb))solve(aa,bb,f,g);else pr[3]++;
        avail[t]++;
        if(timed||found)return;
    }
}
int main(int argc,char**argv){
    cin>>m>>nc;
    for(int i=0;i<m;i++)cin>>adj[i];
    for(int i=0;i<m;i++){cin>>w[i];avail[i]=w[i];}
    for(int i=0;i<nc;i++){
        cin>>cl[i];
        for(int j=0;j<m;j++)if(cl[i]>>j&1){wt[i]+=w[j];members[j][nm[j]++]=i;}
        if(wt[i]==13)C13[n13++]=i;
    }
    for(int i=0;i<=32;i++)dl[i][0]=dr[0][i]=1;
    for(int S=0;S<8192;S++)for(int k=0;k<=13;k++){
        bool hit[2]={};
        for(int o=0;o<2;o++){
            int last=-1;
            for(int t=0;t<14;t++){
                int v=t%2?13-t/2:t/2;
                if(o)v=13-v;
                if(last>=0 && (last==k||v==k)){
                    int j=last==k?v:last;
                    if(S>>(j-(j>k))&1)hit[o]=true;
                }
                last=v;
            }
        }
        if(hit[0]&&hit[1])okgap[S]|=1<<k;
    }
    limit=atoll(argv[1]);deadline=clk::now()+chrono::milliseconds(atoi(argv[2]));
    solve(0,0,0,0);
    cout<<(found?"SAT":timed?"OPEN":"UNSAT")<<" attempts "<<visits<<" leaves "<<leaves
        <<" pruned(end budget,outer budget,clique tail,clique+one)";
    for(int i=0;i<4;i++)cout<<" "<<pr[i];
    cout<<" reached";
    for(int i=0;i<=32 && depths[i];i++)cout<<" "<<depths[i];
    cout<<endl;
}
'''
(work/"search.cpp").write_text(src)
compiler=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert compiler, "Need a C++ compiler for this kernel"
subprocess.run([compiler,"-O3","-std=c++17",str(work/"search.cpp"),"-o",str(work/"search")],check=True)
for idx in (0,1,2,3,4,14,39,70,100,123):
    d=cases[idx]
    inp=" ".join(map(str,[len(d["w"]),len(d["cl"]),*d["adj"],*d["w"],*d["cl"]]))
    tm=monotonic()
    p=subprocess.run([str((work/"search").resolve()),"40000000","14000"],
                     input=inp,text=True,capture_output=True,check=True)
    print("case",idx,d["w"],"seconds",round(monotonic()-tm,2),p.stdout.strip(),flush=True)
    if "WITNESS " in p.stdout:
        line=next(x for x in p.stdout.splitlines() if x.startswith("WITNESS "))
        ml,mr,*v=map(int,line.split()[1:])
        assert np.bincount(v,minlength=len(d["w"])).tolist()==list(d["w"])
        def blue(i,j):return d["adj"][v[i]]>>v[j]&1
        mask=sum(blue(i,j)<<k for k,(i,j) in enumerate(combinations(range(32),2)))
        cnt=sum(blue(i,j)&blue(j,k)&blue(i,k) for i,j,k in combinations(range(32),3))
        print("ordered blue mask",hex(mask),"ranks",ml,mr,"triangles",cnt,"of 4960",flush=True)
        break
```
