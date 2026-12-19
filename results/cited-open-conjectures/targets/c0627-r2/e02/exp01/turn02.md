```python
import itertools
import pathlib
import subprocess
import tempfile
import numpy as np

# Enumerate unordered exceptional bases, pruning by coordinate permutations.
# Column codes are little-endian base 3.
src = r"""
#include <algorithm>
#include <bitset>
#include <iostream>
using namespace std;
using B=bitset<243>;
int d[243][5],wt[243],ng[243],eqp[243],addv[243][243];
int mn[1024][243],ready[1024],cols[5],sums[5][81],lens[5][81];
B keep[1024][243],bad[243][11];

void initpart(int p){
    if(ready[p]) return;
    ready[p]=1;
    for(int v=0;v<243;v++){
        int a[5]; copy(d[v],d[v]+5,a);
        int k=0;
        for(int i=0;i<5;i++) for(int j=i+1;j<5;j++,k++)
            if((p>>k&1) && a[j]>a[i]) swap(a[i],a[j]);
        for(int i=4;i>=0;i--) mn[p][v]=3*mn[p][v]+a[i];
    }
    for(int c=1;c<243;c++) for(int v=c+1;v<243;v++)
        if(mn[p][v]>=c) keep[p][c].set(v);
}
void dfs(int depth,int p,int R,B cand){
    initpart(p);
    for(int c=(depth?cols[depth-1]+1:1);c<243;c++){
        if(!cand[c] || mn[p][c]!=c) continue;
        cols[depth]=c;
        if(depth==4){
            for(int j=0;j<5;j++) cout<<cols[j]<<(j==4?'\n':' ');
            continue;
        }
        B next=cand & keep[p][c];
        for(int j=0;j<R && next.any();j++){
            int s=sums[depth][j], m=lens[depth][j];
            sums[depth+1][j]=s; lens[depth+1][j]=m;
            for(int t=1;t<=2;t++){
                s=addv[s][c];
                sums[depth+1][t*R+j]=s; lens[depth+1][t*R+j]=m+t;
                next &= ~bad[s][m+t];
            }
        }
        if(next.any()) dfs(depth+1,p&eqp[c],3*R,next);
    }
}
int main(){
    for(int v=0;v<243;v++){
        int n=v;
        for(int i=0;i<5;i++){d[v][i]=n%3;n/=3;wt[v]+=d[v][i];}
        for(int i=4;i>=0;i--) ng[v]=3*ng[v]+(3-d[v][i])%3;
        int k=0;
        for(int i=0;i<5;i++) for(int j=i+1;j<5;j++,k++)
            if(d[v][i]==d[v][j]) eqp[v]|=1<<k;
    }
    for(int a=0;a<243;a++) for(int b=0;b<243;b++)
        for(int i=4;i>=0;i--) addv[a][b]=3*addv[a][b]+(d[a][i]+d[b][i])%3;
    for(int s=0;s<243;s++) for(int m=0;m<=10;m++) for(int c=1;c<243;c++){
        int x=s;
        for(int t=1;t<=2;t++){
            x=addv[x][c];
            int L=m+t+wt[ng[x]];
            if(x==0 || L==14 || L==15) bad[s][m].set(c);
        }
    }
    B cand; cand.set(); cand.reset(0); cand &= ~bad[0][0];
    dfs(0,1023,1,cand);
}
"""
with tempfile.TemporaryDirectory() as td:
    path = pathlib.Path(td)
    (path/"enum.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"enum.cpp"),
                    "-o",str(path/"enum")],check=True)
    lines = subprocess.check_output([str(path/"enum")],text=True).splitlines()

pw = 3**np.arange(5)
V = np.arange(243)[:,None]//pw % 3
wt = V.sum(1)
neg = (-V % 3) @ pw
perms = np.array(list(itertools.permutations(range(5))))
perm_codes = V[:,perms] @ pw
reps = {}
for line in lines:
    cols = list(map(int,line.split()))
    orbit = set(map(tuple,np.sort(perm_codes[cols].T,axis=1).tolist()))
    reps[min(orbit)] = 120*len(orbit)
print("orbits",len(reps),"ordered exceptional bases",sum(reps.values()),flush=True)
assert sum(reps.values()) == 68400

H = wt[:,None]+wt[None,:]
for cols,mass in sorted(reps.items()):
    F = V[list(cols)].T
    Fb = V @ F.T
    assert len(set(((Fb % 3) @ pw).tolist())) == 243
    assert not np.isin(wt+(-Fb % 3).sum(1),[14,15]).any()
    Z = ((V[:,None,:]+Fb[None,:,:]) % 3) @ pw
    reach = np.zeros((21,243),dtype=bool)
    reach[H,Z] = True
    D = np.ones((243,243),dtype=bool)
    D[0,1:] = False
    def constrain(m,n):
        # m,n select the two marks, respectively sum(e_i), sum(f_i).
        arg = V+n
        argcode = (arg % 3) @ pw
        raw = m+arg @ F.T
        a = -raw % 3
        lowlen = a.sum(1)+wt+m+n
        carry = (a+raw)//3
        z = ((-carry[:,None,:]-V[None,:,:]) % 3) @ pw
        for L in (37,40,42,45):
            t = L-lowlen
            b = np.flatnonzero((t%3==0)&(t>=0)&(t<=60))
            D[argcode[b]] &= ~reach[t[b,None]//3,z[b]]
        D[:] &= D[neg[:,None],neg[None,:]]
    def stats():
        size = D.sum(1)
        empty = np.flatnonzero(size==0)
        return (len(empty),int(empty[0]) if len(empty) else None,int(size[1:].min()))
    constrain(0,0)
    unmarked = stats()
    if unmarked[0]:
        print(cols,mass,"unmarked (empty, first, min):",unmarked)
    else:
        for m,n in [(1,0),(0,1),(1,1)]:
            constrain(m,n)
        print(cols,mass,"unmarked:",unmarked,"with marks:",stats(),
              "smallest nonzero-input domains:",sorted(D.sum(1)[1:].tolist())[:8])
```

