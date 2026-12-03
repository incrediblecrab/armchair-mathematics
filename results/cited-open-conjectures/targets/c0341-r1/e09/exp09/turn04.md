```python
from itertools import combinations, permutations
from pathlib import Path
import tempfile, subprocess, shutil

# Remove the three-change cap entirely for the requested 46666 seam.
# A disk has 20 nonseam edges. Partition by their exact unit-edge mask.
E = ([(i,(i+1)%5) for i in range(5)]
     + [(5+i,5+(i+1)%5) for i in range(5)]
     + [(i,5+i) for i in range(5)]
     + [((i+1)%5,5+i) for i in range(5)]
     + [(5+i,10) for i in range(5)])
nb=[[] for _ in range(11)]
for j,(u,v) in enumerate(E):
    nb[u].append((v,j)); nb[v].append((u,j))
cy={3:[],4:[],5:[]}
for s in range(11):
    def dfs(p,m):
        for v,j in nb[p[-1]]:
            if v==s and len(p)>=3 and p[1]<p[-1]:
                cy[len(p)].append(m|(1<<j))
            elif len(p)<5 and v>s and v not in p:
                dfs(p+[v],m|(1<<j))
    dfs([s],0)
assert [len(x) for x in cy.values()]==[15,20,42]

C=[(1<<i)|(1<<j) for i,j in combinations(range(5),2)]
pal=[[C.index(sum(1<<p[i] for i in range(5) if a>>i&1)) for a in C]
     for p in permutations(range(5))]
sig=[4,6,6,6,6]
allowed={2:{1,2},4:{0,1},6:{0}}
ss=[]
def gen(s,stab):
    if len(s)==5:
        if (C[s[-1]]&C[s[0]]).bit_count() in allowed[sig[-1]]:
            ss.append(s)
        return
    for j in range(10):
        if s and (C[s[-1]]&C[j]).bit_count() not in allowed[sig[len(s)-1]]:
            continue
        if all(p[j]>=j for p in stab):
            gen(s+[j],[p for p in stab if p[j]==j])
gen([],pal)
assert len(ss)==7
def init(x):
    return '{'+','.join(init(i) if isinstance(i,list) else str(i) for i in x)+'}'
head=('#include <cstdio>\n#include <cstdlib>\n#include <algorithm>\n#include <map>\n'
      '#include <string>\n#include <chrono>\nusing namespace std;\n'
      +''.join(f'const int c{k}[]={init(v)};\n' for k,v in cy.items())
      +f'const int ss[7][5]={init(ss)}, cols[]={init(C)};\n')
cpp=r'''
const int ALL=(1<<25)-1;
int N[4][10], U[4][1024], adj[25];
int pc(int m){return __builtin_popcount((unsigned)m);}
int ix(int m){return __builtin_ctz((unsigned)m);}
long long masks=0,disks=0,nodes=0,queries=0;
map<int,string> frontier;
bool covered[128]={};
int table(int a,int b,int m){
    // a=forced type 2, b=forced type 4, m=type 6.
    // Unknown nonunit edges require overlap exactly 1, valid for BOTH types.
    ++queries;
    int t[25],res=0;
    for(int j=0;j<25;j++) t[j]=((a>>j)&1)?0:((b>>j)&1)?1:((m>>j)&1)?2:3;
    for(int s=0;s<7;s++){
        int h[5];bool live=true;
        for(int i=0;i<5;i++){
            h[i]=N[t[10+i]][ss[s][i]] & N[t[15+i]][ss[s][(i+1)%5]];
            if(!h[i]){live=false;break;}
        }
        if(!live)continue;
        bool ok=false;
        for(int p=0;p<10 && !ok;p++){
            int d[5],j=0;live=true;
            for(int i=0;i<5;i++){
                d[i]=h[i]&N[t[20+i]][p];
                if(!d[i]){live=false;break;}
                if(pc(d[i])<pc(d[j]))j=i;
            }
            if(!live)continue;
            for(int f=d[j];f && !ok;f&=f-1){
                int z=f&-f,q=z;
                for(int k=1;k<5 && q;k++){
                    int i=(j+k)%5;
                    q=U[t[5+(i+4)%5]][q]&d[i];
                }
                if(q & N[t[5+(j+4)%5]][ix(z)])ok=true;
            }
        }
        if(ok)res|=1<<s;
    }
    return res;
}
void record(int t,int a,int m){
    if(covered[t])return;
    for(auto i=frontier.begin();i!=frontier.end();)
        if((i->first&t)==t)i=frontier.erase(i);else ++i;
    string d;
    for(int j=0;j<25;j++)d+=((m>>j)&1)?'6':((a>>j)&1)?'2':'4';
    frontier[t]=d;
    for(int z=0;z<128;z++)if((z&t)==t)covered[z]=true;
}
int vertex(int h){
    int best=-1,j=-1;
    for(int z=h;z;z&=z-1){
        int i=ix(z),deg=pc(adj[i]&h);
        if(deg>best){best=deg;j=i;}
    }
    return j;
}
long long independent(int h){
    if(!h)return 1;
    int j=vertex(h),n=adj[j]&h;
    if(!n)return 1LL<<pc(h);
    h^=1<<j;
    return independent(h)+independent(h&~n);
}
void classify(int a,int b,int m){
    ++nodes;
    int lower=table(a,b,m);
    if(covered[lower])return;
    int opt=ALL&~(a|b|m);
    // Setting every optional edge to 4 always gives a locally eligible disk.
    record(opt?table(a,b|opt,m):lower,a,m);
    if(covered[lower])return;
    if(!opt)abort();
    int j=vertex(opt),bit=1<<j;
    classify(a|bit,b|adj[j],m);
    classify(a,b|bit,m);
}
int main(){
    for(int i=0;i<10;i++)for(int j=0;j<10;j++){
        int q=pc(cols[i]&cols[j]),bit=1<<j;
        if(q>=1)N[0][i]|=bit;
        if(q<=1)N[1][i]|=bit;
        if(q==0)N[2][i]|=bit;
        if(q==1)N[3][i]|=bit;
    }
    for(int t=0;t<4;t++)for(int z=1;z<1024;z++)
        U[t][z]=U[t][z&(z-1)]|N[t][ix(z)];
    auto start=chrono::steady_clock::now();
    for(int mask=0;mask<(1<<20);mask++){
        if(mask && mask%131072==0){
            printf("mask %d/1048576; eligible disks %lld; branch nodes %lld\n",mask,disks,nodes);
            fflush(stdout);
        }
        int m=(mask<<5)|30,a=0,b=1;
        bool ok=true;
        // Triangle: 3 units forbidden; 2 units force the third edge to 2;
        // 1 unit forbids both remaining edges from having type 2.
        for(int c:c3){
            int r=c&~m;
            if(!r){ok=false;break;}
            if((r&(r-1))==0)a|=r;
        }
        if(!ok || (a&b))continue;
        for(int c:c5)if(!(c&~m)){ok=false;break;}
        if(!ok)continue;
        // A 4-cycle with three unit edges forbids type 2 on the last.
        for(int c:c4){
            int r=c&~m;
            if(r && !(r&(r-1)))b|=r;
        }
        if(a&b)continue;
        fill(adj,adj+25,0);
        for(int c:c3){
            int r=c&~m;
            if(pc(r)!=2)continue;
            int x=r&-r,y=r^x;
            adj[ix(x)]|=y;adj[ix(y)]|=x;
            if(a&x)b|=y;
            if(a&y)b|=x;
        }
        if(a&b)continue;
        ++masks;
        disks+=independent(ALL&~(a|b|m));
        classify(a,b,m);
    }
    printf("COMPLETE unit masks %lld; labeled eligible disks %lld; nodes %lld; table queries %lld\n",
           masks,disks,nodes,queries);
    int univ=127,least=8,disjoint=0;
    for(auto const& [t,d]:frontier){
        printf("minimal exact table %d, disk %s\n",t,d.c_str());
        univ&=t;
        for(auto const& [u,e]:frontier){
            least=min(least,pc(t&u));disjoint+=!(t&u);
        }
    }
    printf("universal state mask %d; minimum common orbit count %d; disjoint ordered minimal tables %d\n",
           univ,least,disjoint);
}
'''
print("Seam states, numbered from bit 0 (terminal color bitmasks):",
      [[C[j] for j in s] for s in ss],flush=True)
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"seam.cpp").write_text(head+cpp)
    compiler=shutil.which("g++") or shutil.which("clang++")
    assert compiler,"C++ compiler unavailable"
    subprocess.run([compiler,"-O3","-std=c++17",str(p/"seam.cpp"),"-o",str(p/"seam")],check=True)
    subprocess.run([str(p/"seam")],check=True,timeout=275)
```
