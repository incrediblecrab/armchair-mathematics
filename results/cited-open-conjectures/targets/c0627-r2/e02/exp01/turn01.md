```python
import itertools
import pathlib
import shutil
import subprocess
import tempfile
from collections import Counter
import numpy as np

# Enumerate unordered column sets, using only row and column permutations
# for symmetry. Column code = sum_i column[i]*3**i.
source = r"""
#include <algorithm>
#include <bitset>
#include <iostream>
using namespace std;
using B = bitset<243>;
int dig[243][5], wt[243], negv[243], eqp[243], plusv[243][243];
int mn[1024][243], ready[1024], col[5], vs[5][81], ws[5][81];
B keep[1024][243], bad[243][11];

void partition_data(int p) {
    if (ready[p]) return;
    ready[p]=1;
    for(int v=0;v<243;v++){
        int a[5]; copy(dig[v],dig[v]+5,a);
        int bit=0;
        for(int i=0;i<5;i++) for(int j=i+1;j<5;j++,bit++)
            if((p>>bit&1) && a[j]>a[i]) swap(a[i],a[j]);
        int n=0;
        for(int i=4;i>=0;i--) n=3*n+a[i];
        mn[p][v]=n;
    }
    for(int c=1;c<243;c++) for(int v=c+1;v<243;v++)
        if(mn[p][v]>=c) keep[p][c].set(v);
}
void search(int d,int p,int R,B cand) {
    partition_data(p);
    for(int c=(d?col[d-1]+1:1);c<243;c++){
        if(!cand[c] || mn[p][c]!=c) continue;
        col[d]=c;
        if(d==4){
            for(int i=0;i<5;i++) cout<<col[i]<<(i==4?'\n':' ');
            continue;
        }
        B next=cand & keep[p][c];
        if(next.none()) continue;
        for(int i=0;i<R;i++){
            int s=vs[d][i], m=ws[d][i];
            vs[d+1][i]=s; ws[d+1][i]=m;
            for(int t=1;t<=2;t++){
                s=plusv[s][c];
                vs[d+1][t*R+i]=s; ws[d+1][t*R+i]=m+t;
                next &= ~bad[s][m+t];
            }
            if(next.none()) break;
        }
        if(next.any()) search(d+1,p&eqp[c],3*R,next);
    }
}
int main(){
    for(int v=0;v<243;v++){
        int n=v;
        for(int i=0;i<5;i++){dig[v][i]=n%3;n/=3;wt[v]+=dig[v][i];}
        for(int i=4;i>=0;i--) negv[v]=3*negv[v]+(3-dig[v][i])%3;
        int b=0;
        for(int i=0;i<5;i++) for(int j=i+1;j<5;j++,b++)
            if(dig[v][i]==dig[v][j]) eqp[v]|=1<<b;
    }
    for(int a=0;a<243;a++) for(int b=0;b<243;b++)
        for(int i=4;i>=0;i--) plusv[a][b]=3*plusv[a][b]+(dig[a][i]+dig[b][i])%3;
    // A previous digit choice has second-frame sum s and length m.
    // Test extending by t copies of c and the unique first-frame digits.
    for(int s=0;s<243;s++) for(int m=0;m<=10;m++) for(int c=1;c<243;c++){
        int x=s;
        for(int t=1;t<=2;t++){
            x=plusv[x][c];
            int L=m+t+wt[negv[x]];
            if(x==0 || L==14 || L==15) bad[s][m].set(c);
        }
    }
    B cand; cand.set();cand.reset(0);
    search(0,1023,1,cand);
}
"""
with tempfile.TemporaryDirectory() as td:
    path = pathlib.Path(td)
    (path/"enum.cpp").write_text(source)
    subprocess.run([shutil.which("c++") or "g++", "-O3", "-std=c++17",
                    str(path/"enum.cpp"), "-o", str(path/"enum")], check=True)
    lines = subprocess.check_output([str(path/"enum")], text=True).splitlines()

pw = 3**np.arange(5, dtype=np.int64)
V = (np.arange(243)[:,None] // pw) % 3
wt = V.sum(axis=1)
neg = (-V % 3) @ pw
perms = np.array(list(itertools.permutations(range(5))))
perm_codes = V[:,perms] @ pw
reps = {}
for line in lines:
    cols = list(map(int, line.split()))
    orbit = {tuple(row) for row in np.sort(perm_codes[cols].T, axis=1).tolist()}
    reps[min(orbit)] = len(orbit)*120
print("row/column orbits:", len(reps), "exceptional ordered bases:", sum(reps.values()))

H = wt[:,None] + wt[None,:]
for cols, mass in sorted(reps.items()):
    F = V[list(cols)].T
    Fb = V @ F.T
    lowI = -Fb % 3
    lowlen = lowI.sum(1) + wt
    assert not np.isin(lowlen, [14,15]).any()
    assert len(set((Fb % 3 @ pw).tolist())) == 243
    carry = (lowI + Fb)//3
    # reach[h,z] says that ten high digits with total h have syndrome z.
    Z = ((V[:,None,:]+Fb[None,:,:]) % 3) @ pw
    reach = np.zeros((21,243), dtype=bool)
    reach[H,Z] = True
    D = np.ones((243,243), dtype=bool)
    for b in range(243):
        z = ((-carry[b]-V) % 3) @ pw
        for L in (37,40,42,45):
            t = L-int(lowlen[b])
            if t%3==0 and 0<=t//3<=20:
                D[b] &= ~reach[t//3,z]
    single_empty = np.flatnonzero(~D.any(axis=1))
    D &= D[neg[:,None],neg[None,:]]
    pair_empty = np.flatnonzero(~D.any(axis=1))
    print("cols", cols, "ordered", mass,
          "empty single/paired", len(single_empty), len(pair_empty),
          "first conflicting b", int(pair_empty[0]) if len(pair_empty) else None,
          "smallest paired domain", int(D.sum(1).min()))
`` `
