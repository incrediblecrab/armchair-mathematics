```python
import itertools as I, tempfile, subprocess
from collections import Counter
from pathlib import Path
import numpy as np

B = (1,2,4,8,16,32)
U = tuple(x for x in range(64) if x.bit_count()%2 and x not in B)
def transforms(t):
    for i in range(5):
        a,b = 1<<i,2<<i
        yield tuple(sorted(x^(a|b) if bool(x&a)!=bool(x&b) else x for x in t))
    for j,v in enumerate(t):
        for a in B:
            if v&a:
                yield tuple(sorted(v if k==j else x^(a^v) if x&a else x for k,x in enumerate(t)))
seen=set()
reps=[]
for t in I.combinations(U,4):
    if t in seen: continue
    orbit={t}; todo=[t]
    while todo:
        for s in transforms(todo.pop()):
            if s not in orbit: orbit.add(s); todo.append(s)
    seen.update(orbit)
    if int(np.bitwise_xor.reduce(B+t)): reps.append(t)
print("coverage, expected, nonzero-xor reps:",len(seen),len(list(I.combinations(U,4))),len(reps),reps,flush=True)
assert seen==set(I.combinations(U,4))

def xt(b):
    t=[0]
    for v in b: t += [x^v for x in t]
    return t
gl=np.array([t for b in I.permutations(range(1,16),4) if len(set(t:=xt(b)))==16],dtype=np.uint8)
templates=[]
for r,T in enumerate(reps):
    P=B+T
    C=[sum(1<<j for j,x in enumerate(T) if x&a) for a in B]+[1,2,4,8]
    aut=gl[np.all(np.sort(gl[:,C],axis=1)==sorted(C),axis=1)]
    used=set()
    for M in I.combinations(range(10),2):
        pairs=np.sort(aut[:,[C[i] for i in M]],axis=1).astype(int)
        canon=int(np.min(16*pairs[:,0]+pairs[:,1]))
        if canon in used: continue
        used.add(canon)
        ix0=sorted(range(10),key=lambda i:i in M)
        bas=[]; span=[0]
        for i in ix0:
            if P[i] not in span:
                bas.append(i); span += [s^P[i] for s in span]
        ix=bas+[i for i in ix0 if i not in bas]
        p=[span.index(P[i]) for i in ix[6:]]
        cap=[2 if i in M else 3 for i in ix]
        templates.append((r,p,cap))
print("marked orbits",len(templates),flush=True)

src=r'''
#include <cstdio>
#include <vector>
#include <algorithm>
using namespace std;
const int mask=3*37449;
int cap[10],p[4],col[4],sol,pref[5];
unsigned char hit[13][1<<17];
struct E{int s,l;}; E tab[5][256];
vector<int> cand[4];
void dfs(int d,int n){
    ++pref[d];
    if(d==4){++sol;return;}
    for(int c:cand[d]){
        bool bad=false;int step=0;
        for(int k=1;k<=cap[d+6]&&!bad;++k){
            step=(step+c)&mask;
            for(int i=0;i<n;++i){
                auto a=tab[d][i];int s=(step+a.s)&mask,l=a.l+k;
                if(hit[l][s]){bad=true;break;}
                tab[d+1][k*n+i]={s,l};
            }
        }
        if(!bad){
            copy_n(tab[d],n,tab[d+1]);col[d]=c;
            dfs(d+1,n*(cap[d+6]+1));
        }
    }
}
int main(){
    int r,id=0,total=0;
    while(scanf("%d",&r)==1){
        for(int&i:p)if(scanf("%d",&i)!=1)return 2;
        for(int&i:cap)if(scanf("%d",&i)!=1)return 2;
        for(auto&v:cand)v.clear();
        for(int a=0;a<4096;++a){
            int c=0,par=0,wt=0;bool ok=true;
            for(int i=0;i<6;++i){
                int v=(a>>(2*i))&3;
                c|=v<<(3*i);par|=(v&1)<<i;wt+=v;ok&=v<=cap[i];
            }
            for(int l=0;l<=12;++l)hit[l][c]=ok&&(l+wt==4||l+wt==20);
            if(wt%4==3)for(int j=0;j<4;++j)if(par==p[j])cand[j].push_back(c);
        }
        for(auto&v:cand)if(v.size()!=32)return 3;
        sol=0;dfs(0,1);total+=sol;
        printf("%d %d %d\n",id++,r,sol);
    }
    fprintf(stderr,"prefix counts %d %d %d %d %d\n",pref[0],pref[1],pref[2],pref[3],pref[4]);
}
'''
with tempfile.TemporaryDirectory() as d:
    w=Path(d); (w/"h.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","h.cpp","-o","h"],cwd=w,check=True)
    data="".join(" ".join(map(str,[r]+p+c))+"\n" for r,p,c in templates)
    run=subprocess.run(["./h"],cwd=w,input=data,text=True,capture_output=True,check=True,timeout=210)
    print(run.stderr.strip())
    out=[list(map(int,l.split())) for l in run.stdout.splitlines()]
    by=Counter(); active=[]
    for i,r,n in out:
        by[r]+=n
        if n:
            _,p,c=templates[i]
            active.append((p,sum(1<<j for j,x in enumerate(c) if x==2),n))
    print("heavy-only survivors by unmarked orbit",sorted(by.items()),"total",sum(by.values()))
    print("active templates (4 parity columns, medium index mask, avoiding lifts):",active)
```
