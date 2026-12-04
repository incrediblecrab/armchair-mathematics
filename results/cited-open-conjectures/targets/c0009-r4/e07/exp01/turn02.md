```python
import base64, itertools, math, shutil, subprocess, tempfile, zlib
from collections import Counter
from pathlib import Path

raw = zlib.decompress(base64.b85decode(
    "c-mw5&+vi2p`PI%V@*L#f!&Vg`VWi@3=9VjJoqioz<?sjw-2kNodq795J@zh0P#~VcK"))
assert len(raw) == 4*29
pairs = list(itertools.combinations(range(22), 2))
graphs = []
for k in range(4):
    m = int.from_bytes(raw[29*k:29*k+29], "little")
    g = [0]*22
    for bit, (i,j) in enumerate(pairs):
        if m >> bit & 1:
            g[i] |= 1 << j
            g[j] |= 1 << i
    graphs.append(g)
    print("graph", k, "edges", m.bit_count(), "degrees",
          sorted(Counter(v.bit_count() for v in g).items()),
          "twin sizes", sorted(Counter(g).values()), flush=True)

src = r'''
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstring>
using namespace std;
using Clock=chrono::steady_clock;
int g[22],type[22],rep[22],qty[22],nt,blue[22],path[22],solution[22];
int miss[23][11][2],slack;
unsigned long long nodes[23];
bool timeoutFlag;
Clock::time_point deadline;

// lm[i] is the maximum length so far of a red inward alternating path
// whose first two vertices are position i and a larger position, in that order.
bool dfs(int j,int odd,int even,const unsigned char *lm,int avail){
    if(((++nodes[j])&65535)==0 && Clock::now()>deadline){
        timeoutFlag=true;return false;
    }
    if(j==22){copy(path,path+22,solution);return true;}
    for(int t=0;t<nt;t++)if(qty[t]){
        unsigned char nm[22];
        int cm=0, b=blue[t];
        bool ok=true;
        for(int i=j-1;i>=0;i--){
            nm[i]=lm[i];
            if(b>>path[i]&1)continue;
            int L=max(2,1+cm), R=max(2,1+(int)lm[i]);
            if(L>=10||R>=10){ok=false;break;}
            nm[i]=max((int)lm[i],L);
            cm=max(cm,R);
        }
        if(!ok)continue;
        nm[j]=0;
        int o=odd+miss[j][cm][1],e=even+miss[j][cm][0];
        if(o>slack||e>slack)continue;
        path[j]=t;
        --qty[t];int a=qty[t]?avail:avail^(1<<t);
        // A left endpoint with no remaining red neighbor has its final row
        // maximum. Row and column losses have opposite parities per schedule.
        int ro=0,re=0;
        for(int i=0;i<=j;i++)if(!(a&~blue[path[i]])){
            ro+=miss[21-i][nm[i]][0];re+=miss[21-i][nm[i]][1];
        }
        if(o+ro<=slack&&e+re<=slack&&dfs(j+1,o,e,nm,a))return true;
        ++qty[t];
        if(timeoutFlag)return false;
    }
    return false;
}
int main(){
    for(int j=0;j<=22;j++)for(int h=0;h<=10;h++)
        for(int s=1;s<=8&&s<=j;s++)if(h<s+1)++miss[j][h][s%2];
    for(int k=0;k<4;k++){
        nt=0;int sum=0;
        fill(qty,qty+22,0);fill(blue,blue+22,0);
        for(int i=0;i<22;i++){
            if(scanf("%d",&g[i])!=1)return 2;
            sum+=__builtin_popcount((unsigned)g[i]);
            int t=0;while(t<nt&&g[rep[t]]!=g[i])++t;
            if(t==nt)rep[nt++]=i;
            type[i]=t;++qty[t];
        }
        for(int t=0;t<nt;t++)for(int u=0;u<nt;u++)
            if(g[rep[t]]>>rep[u]&1)blue[t]|=1<<u;
        slack=sum/2-91;
        if(slack<0||slack>1)return 3;
        timeoutFlag=false;memset(nodes,0,sizeof(nodes));
        unsigned char lm[22]={};auto start=Clock::now();
        deadline=start+chrono::seconds(58);
        bool w=dfs(0,0,0,lm,(1<<nt)-1);
        printf("graph %d %s seconds %.3f nodes by prefix length:",k,
            w?"FOUND":timeoutFlag?"PARTIAL":"EXHAUSTED",
            chrono::duration<double>(Clock::now()-start).count());
        for(auto n:nodes)printf(" %llu",n);
        puts("");
        if(w){
            bool used[22]={};printf("order %d",k);
            for(int t:solution){
                int v=0;while(used[v]||type[v]!=t)v++;
                used[v]=true;printf(" %d",v);
            }
            puts("");
        }
        fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="r98order_") as tmp:
    exe = str(Path(tmp)/"search")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src, text=True, check=True)
    data = "\n".join(" ".join(map(str,g)) for g in graphs)
    run = subprocess.run([exe], input=data, text=True, capture_output=True,
                         check=True, timeout=260)
    print(run.stdout, flush=True)
    for line in run.stdout.splitlines():
        if not line.startswith("order "):
            continue
        _,k,*order = line.split()
        g = graphs[int(k)]
        order = list(map(int,order))
        assert sorted(order)==list(range(22))
        edges = {(i,j) for i,j in pairs if g[order[i]]>>order[j]&1}
        red = lambda i,j: (min(i,j),max(i,j)) not in edges
        I=R=C=0
        alt = (0,9,1,8,2,7,3,6,4,5)
        for q in itertools.combinations(range(22),10):
            I += all(red(q[a],q[b]) for a,b in itertools.pairwise(alt))
            R += all(red(q[9-a],q[9-b]) for a,b in itertools.pairwise(alt))
        for a,b,c in itertools.combinations(range(22),3):
            C += (a,b) in edges and (a,c) in edges and (b,c) in edges
        print("blue edge list",sorted(edges))
        print("subsets checked",math.comb(22,10),math.comb(22,3),"counts",(I,R,C))
```
