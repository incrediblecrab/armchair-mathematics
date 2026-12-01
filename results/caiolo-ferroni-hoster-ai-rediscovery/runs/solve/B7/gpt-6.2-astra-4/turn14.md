```python
import os, subprocess, tempfile, time
from itertools import combinations
from collections import Counter
from math import comb
# Enumerate all binary rank-five matroids up to isomorphism by fixing a basis.
cpp=r'''
#include <cstdio>
#include <vector>
#include <array>
#include <cstdint>
using namespace std;
int pts[26],idx[32],tab[17][4][256],en[17];
vector<uint64_t> seen(1<<20);
int main(){
 int k=0;
 for(int u=1;u<32;u++)if(u&(u-1)){pts[k]=u;idx[u]=k++;}
 for(int j=0;j<17;j++){
    int v=(j>=2?2*(j-1)+1:0);
    en[j]=j>=2?1<<idx[v]:0;
    for(int t=0;t<26;t++){
        int x=pts[t],y;
        if(j==0)y=((x<<1)&31)|(x>>4);
        else if(j==1)y=(x&28)|((x&1)<<1)|((x&2)>>1);
        else y=(x==v||!(x&1))?x:x^v^1;
        tab[j][t/8][1<<(t%8)]=1<<idx[y];
    }
    for(int l=0;l<4;l++)for(int x=1;x<256;x++)if(x&(x-1))
        tab[j][l][x]=tab[j][l][x&-x]|tab[j][l][x&(x-1)];
 }
 vector<int> q;
 for(int root=0;root<(1<<26);root++){
    if((seen[root>>6]>>(root&63))&1)continue;
    q.clear();q.push_back(root);seen[root>>6]|=1ull<<(root&63);
    for(size_t t=0;t<q.size();t++){
        int x=q[t];
        for(int j=0;j<17;j++){
            if(j>=2&&!(x&en[j]))continue;
            int y=tab[j][0][x&255]|tab[j][1][(x>>8)&255]|tab[j][2][(x>>16)&255]|tab[j][3][x>>24];
            uint64_t bit=1ull<<(y&63);
            if(!(seen[y>>6]&bit)){seen[y>>6]|=bit;q.push_back(y);}
        }
    }
    printf("%d %zu\n",root,q.size());
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    name=os.path.join(d,'go')
    result=subprocess.run(['c++','-x','c++','-','-std=c++17','-O3','-o',name],input=cpp,text=True,capture_output=True)
    if result.returncode:raise RuntimeError(result.stderr)
    reps=[tuple(map(int,L.split())) for L in subprocess.check_output([name],text=True).splitlines()]
print("representatives",len(reps),"coverage",sum(n for _,n in reps),flush=True)
assert sum(n for _,n in reps)==2**26
U=range(1,32);basis=[1,2,4,8,16];extras=[u for u in U if u not in basis]
# Ambient subspaces as bit sets of nonzero vectors.
spaces=[0];L={0}
for i in range(5):
    nxt=set()
    for s in L:
        for x in U:
            if s>>x&1:continue
            nxt.add(s|(1<<x)|sum(1<<(x^y) for y in U if s>>y&1))
    L=nxt;spaces.extend(sorted(L))
rank=[s.bit_count().bit_length() for s in spaces]
below=[[j for j,t in enumerate(spaces[:i]) if t&s==t] for i,s in enumerate(spaces)]
hyp=[[spaces[j] for j in v if rank[j]+1==rank[i]] for i,v in enumerate(below)]
def H(E):
    F=[];p=None
    for i,(s,k) in enumerate(zip(spaces,rank)):
        if not k:F.append([1]);continue
        if any((E&s)&~t==0 for t in hyp[i]):F.append(None);continue
        row=[0]*(k+1);p=[0]*k
        for j in below[i]:
            a=F[j]
            if a is None:continue
            delta=k-rank[j];sg=(-1)**(delta-1)
            for u,c in enumerate(a):
                for v in range(delta):
                    row[u+v]+=sg*c;p[u+v]+=sg*c
                row[u+delta]+=sg*c
        F.append(row)
    assert p==p[::-1]
    return p
best=None; dist=Counter()
for root,n in reps:
    E=sum(1<<u for u in basis)+sum(1<<u for i,u in enumerate(extras) if root>>i&1)
    p=H(E);a=p[0];b=p[1]-4*a;c=p[2]-6*a-2*b
    disc=b*b-4*a*c
    if min(a,b,c,disc)<0:
        print("WITNESS",[u for u in U if E>>u&1],p,(a,b,c),disc);break
    score=disc/(b*b)
    if best is None or score<best[0]:best=(score,E,p,(a,b,c),disc)
    dist[E.bit_count()]+=1
else:print("All pass. Counts by size:",sorted(dist.items()),"closest:",best)
```
