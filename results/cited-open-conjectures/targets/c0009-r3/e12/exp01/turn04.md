```python
import itertools
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

# Test whether the window search actually covers ALL blue-clean orders,
# not just the originally prescribed interleavings.
S = 11
def red(x, y):
    return (x-y) % S in (0, 1, 2, 9, 10)

def windows(w):
    # Greedy minimum lifted anchor at each position. The initial anchor
    # has just three possibilities; the closing anchor is first+11.
    for first in range(w[0]-2, w[0]+1):
        a = first
        for x in w:
            lift = a + (x-a) % S
            a = max(a, lift-2)
        if a <= first+S:
            return True
    return False

def clean_insert(w, gap, z):
    # A new blue perimeter must use z, then three old sites in this order.
    one = set()
    two = set()
    for x in w[gap:]+w[:gap]:
        if not red(z,x) and any(not red(x,y) for y in two):
            return False
        if any(not red(x,y) for y in one):
            two.add(x)
        if not red(z,x):
            one.add(x)
    return True

orders = [(0,)]
for z in range(1,S):
    orders = [w[:k]+(z,)+w[k:] for w in orders for k in range(1,len(w)+1)
              if clean_insert(w,k,z)]
    print("blue-clean circular single-copy orders through site",z,len(orders),flush=True)
classification = Counter((windows(w),windows(w[::-1])) for w in orders)
print("forward/reverse window classification",dict(classification),flush=True)
exceptions = [w for w in orders if not windows(w) and not windows(w[::-1])]
if exceptions:
    print("first nonwindow skeleton",exceptions[0],flush=True)

# Why single-copy coverage can suffice for arbitrary multiplicities:
# In a blue-clean circle all occurrences of x form one run after projecting
# onto x and its blue neighbors, else x,y,x,z is a blue perimeter. Hence
# copies can be packed by swaps across red neighbors only. Previously packed
# sites can be moved as units. Such swaps preserve blue cleanliness.
# In a window order, lifted labels differing by >=3 occur in increasing
# order. Adjacent red sites cannot have lifts differing by >=9: an occupied
# site three lifts from the smaller would have to be between them. Thus a
# red adjacent swap preserves the lift inequalities; the running maximum
# lift minus two supplies valid anchors. Expanding a packet also preserves
# them. So if exceptions is empty, the exhaustive window test below applies
# to every order of each specified multiset (reversal is allowed).

src = r"""
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
using Clock=chrono::steady_clock;
int a,c,t[11],w[10][40],seq[]={3,10,4,9,5,8,6,7};
bool red[14][14],expired,found;
long long trials[9],alive[9];
Clock::time_point deadline;

bool bad(const int *s,int n){
    int row[40];
    fill(row,row+n,1);
    for(int j=1;j<n;j++){
        int col=1;
        for(int i=j-1;i>=0;i--) if(red[s[i]][s[j]]){
            int f=1+col,g=1+row[i];
            if(f>=a || g>=a) return true;
            row[i]=max(row[i],f);col=max(col,g);
        }
    }
    return false;
}
void visit(int,int);
void insert(int d,int n,int z,int lo,int hi,int left,int *gaps,int u){
    if(left){
        for(int p=lo;p<=hi && !expired && !found;p++){
            gaps[u]=p;insert(d,n,z,p,hi,left-1,gaps,u+1);
        }
    }else{
        int pos=0,v=0;
        for(int j=0;j<=n;j++){
            while(v<u && gaps[v]==j){w[d+1][pos++]=z;++v;}
            if(j<n) w[d+1][pos++]=w[d][j];
        }
        visit(d+1,pos);
    }
}
void visit(int d,int n){
    ++trials[d];
    if((trials[d]&8191)==0 && Clock::now()>=deadline){expired=true;return;}
    if(bad(w[d],n)) return;
    ++alive[d];
    if(d==8){
        printf("CANDIDATE %d ",a);
        for(int j=0;j<n;j++) putchar("0123456789A"[(c+w[d][j])%11]);
        puts(""); fflush(stdout);found=true;return;
    }
    int z=seq[d],lo=0,hi=n;
    for(int j=0;j<n;j++){
        if(w[d][j]<=z-3) lo=j+1;
        if(w[d][j]>=z+3) hi=min(hi,j);
    }
    int gaps[8];
    insert(d,n,z,lo,hi,t[(c+z)%11],gaps,0);
}
int main(){
    int transfer[]={4,3,1,5,1,3,5,1,3,4,1};
    for(int i=0;i<14;i++) for(int j=0;j<14;j++){
        int v=abs(i-j)%11;red[i][j]=(min(v,11-v)<=2);
    }
    for(a=9;a<=10;a++){
        for(int i=0;i<11;i++) t[i]=(a==9?3-i%2:transfer[i]);
        for(c=0;c<11;c++){
            memset(trials,0,sizeof trials);memset(alive,0,sizeof alive);
            expired=found=false;deadline=Clock::now()+chrono::seconds(a==9?3:17);
            int b[16],n=0;
            for(int z=0;z<3;z++) for(int j=0;j<t[(c+z)%11];j++) b[n++]=z;
            do{
                for(int cut=0;cut<=n && !expired && !found;cut++){
                    for(int j=0;j<n;j++) w[0][j]=b[j]+(j<cut?0:11);
                    visit(0,n);
                }
                if(expired || found) break;
            }while(next_permutation(b,b+n));
            printf("a=%d c=%d %s",a,c,found?"FOUND":expired?"PARTIAL":"EXHAUSTED");
            for(int d=0;d<=8;d++) printf(" %lld/%lld",trials[d],alive[d]);
            puts("");fflush(stdout);
            if(found) return 0;
        }
    }
}
"""
def certify(word, a):
    w = tuple(int(c,16) for c in word)
    r = [[red(x,y) for y in w] for x in w]
    blue4 = sum(not(r[i][j] or r[j][k] or r[k][l] or r[l][i])
                for i,j,k,l in itertools.combinations(range(len(w)),4))
    # Count both rank traversals literally on every sorted a-set.
    pattern = tuple(i//2 if i%2==0 else a-1-i//2 for i in range(a))
    count = []
    for p in (pattern,tuple(a-1-x for x in pattern)):
        edges = tuple(zip(p,p[1:]))
        count.append(sum(all(r[v[i]][v[j]] for i,j in edges)
                         for v in itertools.combinations(range(len(w)),a)))
    print("certificate",word,"red low/high",count,"blue perimeters",blue4,flush=True)
    assert count==[0,0] and blue4==0

with tempfile.TemporaryDirectory() as td:
    exe = str(Path(td)/"windows")
    subprocess.run(["c++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    with subprocess.Popen([exe],text=True,stdout=subprocess.PIPE) as p:
        for line in p.stdout:
            print(line.rstrip(),flush=True)
            if line.startswith("CANDIDATE "):
                _, a, word = line.split()
                certify(word,int(a))
        assert p.wait()==0
```
