```python
import itertools
import subprocess
import tempfile
from functools import lru_cache
from math import comb, prod
from pathlib import Path

# Keep the 27 old vertices in their supplied cyclic order, insert distinct
# sites 2,4,7,10 into arbitrary gaps, then test every linear cut. Also count
# separately the cuts that preserve the supplied *linear* seed order.
src = r"""
#include <algorithm>
#include <cstdio>
#include <cstring>
using namespace std;
constexpr int old=27, total=31;
int add[]={2,4,7,10}, blue[11], w[5][32];
long long clean[16], hist[16][2][32];
int best[16][2];
char example[16][2][32];
const char *digits="0123456789A";

bool new_perimeter(const int *s,int n,int gap,int z){
    // After z, in cyclic order, track endpoints reached by exactly one
    // and exactly two blue edges from z. A third edge plus closure suffices.
    int one=0,two=0;
    for(int k=0;k<n;k++){
        int x=s[(gap+k)%n],bit=1<<x;
        if((blue[z]&bit) && (blue[x]&two)) return true;
        if(blue[x]&one) two|=bit;
        if(blue[z]&bit) one|=bit;
    }
    return false;
}

void visit(int mask,int depth,int next){
    const int *s=w[depth]; int n=old+depth;
    clean[mask]++;
    int row[32],col[32],m[32];
    fill(row,row+n,1);fill(col,col+n,1);fill(m,m+n+1,1);
    // Increasing arc span means row/column maxima refer only to shorter arcs.
    for(int len=1;len<n;len++){
        m[n]=m[0];
        for(int i=0,j=len;i<n;i++,j=(j+1==n?0:j+1)){
            int v=max(m[i],m[i+1]);
            if(!(blue[s[i]] & (1<<s[j]))){
                int f=1+col[j],g=1+row[i];
                row[i]=max(row[i],f);col[j]=max(col[j],g);
                v=max(v,max(f,g));
            }
            m[i]=v;
        }
    }
    int last=n-1;
    while(find(add,add+4,s[last])!=add+4) --last;
    for(int cut=0;cut<n;cut++){
        int fixed=(cut==0 || cut>last);
        for(int mode=0;mode<=fixed;mode++){
            hist[mask][mode][m[cut]]++;
            if(m[cut]<best[mask][mode]){
                best[mask][mode]=m[cut];
                for(int j=0;j<n;j++)
                    example[mask][mode][j]=digits[s[(cut+j)%n]];
            }
        }
    }
    for(int b=next;b<4;b++) for(int gap=1;gap<=n;gap++){
        if(new_perimeter(s,n,gap,add[b])) continue;
        int *out=w[depth+1];
        copy(s,s+gap,out);out[gap]=add[b];copy(s+gap,s+n,out+gap+1);
        visit(mask|(1<<b),depth+1,b+1);
    }
}
int main(){
    const char *seed="AGGAAGGBBBBCBDCCDDDDFEF F EFE";
    // Build the seed from vertex sets, not from letter runs.
    (void)seed;
    int a[]={0,3,4},b[]={7,8,9,10,12},c[]={11,14,15},
        d[]={13,16,17,18,19},e[]={21,24,26},f[]={20,22,23,25},g[]={1,2,5,6};
    for(int i:a) w[0][i]=1;
    for(int i:b) w[0][i]=3;
    for(int i:c) w[0][i]=5;
    for(int i:d) w[0][i]=6;
    for(int i:e) w[0][i]=8;
    for(int i:f) w[0][i]=9;
    for(int i:g) w[0][i]=0;
    for(int i=0;i<11;i++) for(int j=0;j<11;j++){
        int delta=(i-j+11)%11;
        if(delta>=3 && delta<=8) blue[i]|=1<<j;
    }
    for(int i=0;i<16;i++) best[i][0]=best[i][1]=32;
    visit(0,0,0);
    for(int mask=0;mask<16;mask++) for(int mode=0;mode<2;mode++){
        printf("%d %d %lld %s",mask,mode,clean[mask],
               example[mask][mode][0]?example[mask][mode]:"-");
        for(int l=1;l<32;l++) if(hist[mask][mode][l])
            printf(" %d:%lld",l,hist[mask][mode][l]);
        puts("");
    }
}
"""

groups = ((1,(0,3,4)), (3,(7,8,9,10,12)), (5,(11,14,15)),
          (6,(13,16,17,18,19)), (8,(21,24,26)), (9,(20,22,23,25)),
          (0,(1,2,5,6)))
seed = [None]*27
for x, indices in groups:
    for i in indices:
        assert seed[i] is None
        seed[i] = x
adds = (2,4,7,10)

@lru_cache(None)
def audit(word):
    w = tuple(int(c,16) for c in word)
    n = len(w)
    r = [[(x-y)%11 in (0,1,2,9,10) for y in w] for x in w]
    pairs = list(itertools.combinations(range(n),2))
    blue4 = sum(not(r[i][j] or r[j][k] or r[k][l] or r[l][i])
                for i,j,k,l in itertools.combinations(range(n),4))
    @lru_cache(None)
    def paths(i,j,low,k):
        if j-i+1 < k or not r[i][j]:
            return 0
        if k == 2:
            return 1
        return sum(paths(h,j,False,k-1) if low else paths(i,h,True,k-1)
                   for h in range(i+1,j))
    length = [1,1]
    forbidden = None
    for k in range(2,n+1):
        counts = tuple(sum(paths(i,j,d,k) for i,j in pairs) for d in (True,False))
        if k == 10:
            forbidden = counts
        for d in range(2):
            if counts[d]:
                length[d] = k
        if not any(counts):
            break
    return (sum(not r[i][j] for i,j in pairs),blue4,
            forbidden or (0,0),tuple(length))

with tempfile.TemporaryDirectory() as td:
    exe = str(Path(td)/"transfer")
    subprocess.run(["c++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    lines = subprocess.check_output([exe],text=True).splitlines()

for line in lines:
    mask,mode,clean,word,*bins = line.split()
    mask,mode,clean = map(int,(mask,mode,clean))
    extra = tuple(x for k,x in enumerate(adds) if (mask>>k)&1)
    n = 27+len(extra)
    h = dict(tuple(map(int,b.split(":"))) for b in bins)
    circular_total = prod(range(27,n))
    total = (prod(range(28,n+1)) if mode else circular_total*n)
    if not mode:
        assert sum(h.values()) == clean*n
    print("added",extra,"fixed-seed" if mode else "all-cuts",
          "blue-clean / all linear layouts",sum(h.values()),"/",total,
          "longest-reflective histogram",h)
    if word != "-":
        w = [int(c,16) for c in word]
        base = [x for x in w if x not in adds]
        assert sorted(x for x in w if x in adds) == list(extra)
        assert base == seed if mode else any(base == seed[k:]+seed[:k] for k in range(27))
        cert = audit(word)
        assert cert[1] == 0 and max(cert[3]) == min(h)
        if mask == 15 or (len(extra)==3 and min(h)<=9) or mask == 0:
            print("best word",word,"blue edges / blue C4 / red P10 low,high / longest low,high:",
                  cert,flush=True)
```
