```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

# The refutations need survivor => AP6, not AP6 => survivor.
# Check that implication separately for all eight schedules, while checking
# the interval DP and the complementary-arc test for actual equivalence.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;
using I=int64_t;

void check(int n){
    U e[7][7]={},before[4][21]={};
    int ne=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,ne++)
        e[i][j]=e[j][i]=1u<<ne;
    const U limit=1u<<ne;
    // 0: outer column min row; 1: outer row max column;
    // 2: inner row min column; 3: inner column max row.
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        int id=__builtin_ctz(e[i][j]);
        for(int x=0;x<i;x++)before[0][id]|=e[x][j];
        for(int x=j+1;x<n;x++)before[1][id]|=e[i][x];
        for(int x=i+1;x<j;x++){
            before[2][id]|=e[i][x];
            before[3][id]|=e[x][j];
        }
    }
    vector<U> peel[4];
    for(int t=0;t<4;t++){
        peel[t].resize(limit);
        for(U m=1;m<limit;m++){
            U z=0;
            for(U q=m;q;q&=q-1){
                U b=q&-q;
                if(before[t][__builtin_ctz(b)]&m)z|=b;
            }
            peel[t][m]=z;
        }
    }
    vector<U> mc,ap;
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)
    for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++)
    for(int f=d+1;f<n;f++)for(int g=f+1;g<n;g++){
        mc.push_back(e[a][b]|e[b][c]|e[c][d]|e[d][f]|e[f][g]|e[a][g]);
        ap.push_back(e[a][g]|e[b][g]|e[b][f]|e[c][f]|e[c][d]);
    }
    vector<U> paths[7][7];
    for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b){
        int dist=(b+n-a)%n;
        for(int s=1;s<dist;s++)for(int t=s+1;t<dist;t++){
            int x=(a+s)%n,y=(a+t)%n;
            paths[a][b].push_back(e[a][x]|e[x][y]|e[y][b]);
        }
    }
    array<array<int,4>,8> sched;
    for(int k=0;k<8;k++){
        int o=0,h=0;
        for(int t=0;t<4;t++){
            bool inner=t<3 && ((k>>t)&1);
            sched[k][t]=inner?2+((h++)%2):(o++)%2;
        }
    }
    I reds=0,blues=0,det[8]={};
    for(U blue=0;blue<limit;blue++){
        bool redtarget=false,bluetarget=false;
        for(U z:mc)redtarget|=!(z&blue);
        for(U z:ap)bluetarget|=(z&blue)==z;
        reds+=redtarget;blues+=bluetarget;
        bool opposite=false;
        for(int a=0;a<n && !opposite;a++)for(int b=a+1;b<n;b++){
            bool ab=false,ba=false;
            for(U z:paths[a][b])ab|=!(z&blue);
            if(ab)for(U z:paths[b][a])ba|=!(z&blue);
            opposite|=ab&&ba;
        }
        assert(opposite==redtarget);
        int L[7][7]={},R[7][7]={};
        for(int i=0;i<n;i++)L[i][i]=R[i][i]=1;
        bool dp=false;
        for(int d=1;d<n;d++)for(int i=0;i+d<n;i++){
            int j=i+d;
            L[i][j]=L[i][j-1];R[i][j]=R[i+1][j];
            if(blue&e[i][j]){
                L[i][j]=max(L[i][j],1+R[i+1][j]);
                R[i][j]=max(R[i][j],1+L[i][j-1]);
            }
            dp|=L[i][j]>=6;
        }
        assert(dp==bluetarget);
        for(int k=0;k<8;k++){
            U q=blue;
            for(int t:sched[k])q=peel[t][q];
            assert(!q || bluetarget);
            det[k]+=q!=0;
        }
    }
    printf("n=%d colourings=%u containing_MC6=%lld containing_AP6=%lld; "
           "survivor detections by schedule:",n,limit,(long long)reds,(long long)blues);
    for(auto x:det)printf(" %lld",(long long)x);
    puts("");fflush(stdout);
}
int main(){check(6);check(7);}
'''
with TemporaryDirectory(prefix="anchor_audit_",dir=".") as d:
    f=Path(d)/"audit.cpp"
    f.write_text(cpp)
    exe=f.with_suffix("").resolve()
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3",str(f),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True,timeout=240)

# Matching lower bound: verify the actual ordered targets on every six-set.
def lower_blue(i,j):
    if j<5 or i>=24: return True
    if 5<=i and j<24: return j-i<5
    if i<5 and j<24: return i in (1,3) and j in (5,6,7)
    if i>=5: return i >= (20 if j==25 else 23)
    return i in (0,2,4) and j in (24,26)

blue={p for p in combinations(range(27),2) if lower_blue(*p)}
rc=bc=0
for a,b,c,d,e,f in combinations(range(27),6):
    rc+=all(p not in blue for p in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
    bc+=all(p in blue for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
print("27-vertex lower colouring:",len(blue),"blue edges;",comb(27,6),
      "six-subsets; red MC6 =",rc,"blue AP6 =",bc,flush=True)
assert (len(blue),rc,bc)==(97,0,0)
```
