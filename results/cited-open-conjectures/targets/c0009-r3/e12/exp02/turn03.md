```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import product
from pathlib import Path
import shutil, subprocess, tempfile

# Recover every half-word with maximum <=12, to distinguish a single
# forbidden traversal from many and identify positions common to all of them.
def weights(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in weights(n-i, k-1):
                yield (i,) + rest

cases = []
for name, alphabet in [('A',(3,0,5,6,7)), ('B',(1,4,7,6))]:
    for half in range(14):
        c = 27-2*half
        for ns in weights(half,len(alphabet)):
            a = [0]*8
            for x,k in zip(alphabet,ns):
                a[x] = k
            m = [a[x]+a[(4-x)%8]+c*(x==2) for x in range(8)]
            d = [m[(x-1)%8]+m[(x+1)%8]+m[(x+4)%8] for x in range(8)]
            if sum(x*y for x,y in zip(m,d)) >= 272 and all(not x or y<=11 for x,y in zip(m,d)):
                cases.append(' '.join(map(str,(name,c,*a))))

src = r'''
#include <algorithm>
#include <iostream>
using namespace std;
int H[27][27], w[27], rem[8], c;
char family;
bool red(int x,int y) { int d=(x+8-y)%8; return d!=1 && d!=4 && d!=7; }
void generate(int h) {
    if (!h) {
        cout<<family<<" "<<c<<" ";
        for(int i=0;i<(27-c)/2;++i) cout<<w[i];
        cout<<"\n";
        return;
    }
    int i=h-1, r=26-i;
    for(int x=0;x<8;++x) if(rem[x]) {
        w[i]=x; w[r]=(12-x)%8; H[i][i]=1;
        int low=1;
        bool ok=true;
        for(int j=i+1;j<r;++j) {
            int high=H[i+1][j];
            if(red(x,w[j])) {
                H[i][j]=max(high,1+low);
                low=max(low,1+high);
            } else H[i][j]=high;
            if(max(low,H[i][j])>12) {ok=false;break;}
        }
        if(!ok) continue;
        H[i][r]=low+red(x,w[r]);
        if(H[i][r]>12) continue;
        --rem[x]; generate(h-1); ++rem[x];
    }
}
int main() {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    while(cin>>family>>c) {
        for(auto &k:rem) cin>>k;
        int h=(27-c)/2;
        for(int j=h;j<27-h;++j) {w[j]=2;H[h][j]=1+j-h;}
        if(c<=12) generate(h);
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/'words')
    cc = next(p for s in ('c++','g++','clang++') if (p:=shutil.which(s)))
    subprocess.run([cc,'-std=c++17','-O3','-x','c++','-','-o',exe],input=src,text=True,check=True)
    words = subprocess.run([exe], input='\n'.join(cases)+'\n',text=True,
                           capture_output=True,check=True,timeout=240).stdout.splitlines()
assert len(words)==len(set(words))==4394

def expand(u,c):
    return tuple(map(int,u))+(2,)*c+tuple((4-int(x))%8 for x in u[::-1])

# A state is (longest order, number of maximizing subsets, intersection
# of their position masks). The two branches being merged are disjoint.
def merge(a,b):
    if a[0]!=b[0]:
        return a if a[0]>b[0] else b
    return a[0],a[1]+b[1],a[2]&b[2]
def attach(a,i):
    return a[0]+1,a[1],a[2]|(1<<i)
def score(w):
    n=len(w)
    L=[[None]*n for _ in w]
    H=[[None]*n for _ in w]
    for i in range(n-1,-1,-1):
        H[i][i]=L[i][i]=(1,1,1<<i)
        for j in range(i+1,n):
            a,b=L[i][j-1],H[i+1][j]
            if (w[i]-w[j])%8 in (1,4,7):
                L[i][j],H[i][j]=a,b
            else:
                L[i][j],H[i][j]=merge(a,attach(b,i)),merge(b,attach(a,j))
    return reduce(merge,(row[-1] for row in L)), reduce(merge,H[0])

by=defaultdict(list)
for line in words:
    f,cs,u=line.split()
    c=int(cs)
    a,b=score(expand(u,c))
    assert a[:2]==b[:2] and a[0]==12
    assert a[2]==int(f'{b[2]:027b}'[::-1],2)
    by[f,c].append((a[1],u,a[2]&b[2]))
assert {k:len(v) for k,v in by.items()}=={
    ('A',1):311,('A',3):13,('A',5):1876,
    ('B',1):305,('B',3):13,('B',5):1876}
for k,vs in sorted(by.items()):
    m=min(x[0] for x in vs)
    print(k,"min #red 12-sets per orientation",m,"attained",sum(x[0]==m for x in vs),
          "example",min(x[1] for x in vs if x[0]==m),
          "words admitting a deletion that kills both orientations",sum(bool(x[2]) for x in vs))
repairs=[(not bool(mask&(1<<13)),q,f,c,u,mask)
         for (f,c),vs in by.items() for q,u,mask in vs if mask]
if repairs:
    _,q,f,c,u,mask=min(repairs)
    i=13 if (mask>>13)&1 else (mask&-mask).bit_length()-1
    w=expand(u,c)
    reduced=w[:i]+w[i+1:]
    print("deletion certificate: family,c,U,original count per orientation,all common positions:",
          f,c,u,q,[j for j in range(27) if (mask>>j)&1])
    print("delete index",i,"26-word",''.join(map(str,reduced)),
          "endpoint maxima",tuple(s[0] for s in score(reduced)))
```
