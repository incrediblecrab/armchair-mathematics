```python
import itertools as I, json, os, subprocess, tempfile
from pathlib import Path
from collections import Counter
import numpy as np

work = Path("/tmp/egz108-vesqwxtl")
if not work.is_dir():
    work = Path(tempfile.mkdtemp(prefix="egz108-"))
print("workspace", work, flush=True)
B = tuple(1 << i for i in range(6))
U = tuple(x for x in range(64) if x.bit_count() % 2 and x not in B)

def transforms(T):
    for i in range(5):
        a,b = 1<<i,2<<i
        yield tuple(sorted(x ^ (a|b) if bool(x&a) != bool(x&b) else x for x in T))
    for j,v in enumerate(T):
        for a in B:
            if v&a:
                # The outgoing basis point a has coordinates v in the new basis.
                yield tuple(sorted(v if k==j else x^(a^v) if x&a else x
                                   for k,x in enumerate(T)))

seen=set()
reps=[]
for T in I.combinations(U,4):
    if T in seen: continue
    orbit={T}
    todo=[T]
    while todo:
        for t in transforms(todo.pop()):
            if t not in orbit:
                orbit.add(t)
                todo.append(t)
    seen.update(orbit)
    if np.bitwise_xor.reduce(B+T)!=0:
        reps.append(T)
assert len(seen)==14950 and len(reps)==12

def xor_table(cols):
    t=[0]
    for v in cols: t += [x^v for x in t]
    return t

gl=np.array([t for basis in I.permutations(range(1,16),4)
             if len(set(t:=xor_table(basis)))==16],dtype=np.uint8)
templates=[]
for T in reps:
    P=B+T
    cols=[sum(1<<j for j,x in enumerate(T) if x&a) for a in B]+[1,2,4,8]
    aut=gl[np.all(np.sort(gl[:,cols],axis=1)==np.sort(cols),axis=1)]
    used=set()
    for M in I.combinations(range(10),2):
        canon=min(int(x)*16+int(y) for x,y in np.sort(aut[:,[cols[i] for i in M]],axis=1))
        if canon in used: continue
        used.add(canon)
        H=[i for i in range(10) if i not in M]
        bas=[]
        span=[0]
        for i in H+list(M):
            if P[i] not in span:
                bas.append(i)
                span += [s^P[i] for s in span]
        assert len(bas)==6
        ix=bas+[i for i in H+list(M) if i not in bas]
        templates.append(([span.index(P[i]) for i in ix],[j for j,i in enumerate(ix) if i in M]))
(work/"templates.json").write_text(json.dumps(templates))
(work/"templates.txt").write_text("".join(
    " ".join(map(str,p[6:]+[2 if i in med else 3 for i in range(10)]))+"\n"
    for p,med in templates))
print("unmarked, marked",len(reps),len(templates),"media in basis",
      dict(Counter(sum(i<6 for i in med) for p,med in templates)),flush=True)

src=r'''
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std;
const int MASK=3*(1+8+64+512+4096+32768);
int p[4],cap[10],col[4],nsol,tid;
vector<int> candidates[4];
unsigned char hit[16][1<<17];
struct entry { int s,len; };
entry tab[5][256];
FILE* out;
void visit(int d,int n){
    if(d==4){
        uint32_t rec[5]={(uint32_t)tid,(uint32_t)col[0],(uint32_t)col[1],(uint32_t)col[2],(uint32_t)col[3]};
        fwrite(rec,sizeof(rec),1,out); ++nsol;return;
    }
    for(int c:candidates[d]){
        int step=0;
        bool bad=false;
        for(int k=1;k<=cap[d+6]&&!bad;++k){
            step=(step+c)&MASK;
            for(int i=0;i<n;++i){
                auto a=tab[d][i];int s=(step+a.s)&MASK,l=a.len+k;
                if(hit[l][s]){bad=true;break;}
                tab[d+1][k*n+i]={s,l};
            }
        }
        if(!bad){
            copy_n(tab[d],n,tab[d+1]);col[d]=c;
            visit(d+1,n*(cap[d+6]+1));
        }
    }
}
int main(){
    out=fopen("heavy.bin","wb");
    int total=0,maxsol=0;
    for(tid=0;scanf("%d%d%d%d",p,p+1,p+2,p+3)==4;++tid){
        for(int&i:cap)if(scanf("%d",&i)!=1)return 2;
        for(auto&v:candidates)v.clear();
        for(int a=0;a<4096;++a){
            int c=0,par=0,wt=0;bool ok=true;
            for(int i=0;i<6;++i){
                int v=(a>>(2*i))&3;
                c|=v<<(3*i);par|=(v&1)<<i;wt+=v;ok&=v<=cap[i];
            }
            for(int l=0;l<=12;++l)hit[l][c]=ok&&(l+wt==4||l+wt==20);
            // Store negative columns; the six basis counts equal their combination.
            if(wt%4==3)for(int d=0;d<4;++d)if(par==p[d])candidates[d].push_back(c);
        }
        for(auto&v:candidates)if(v.size()!=32)return 3;
        nsol=0;visit(0,1);total+=nsol;maxsol=max(maxsol,nsol);
    }
    fclose(out);printf("mod-4 heavy-only avoiding lifts: %d across %d templates; maximum %d\n",total,tid,maxsol);
}
'''
(work/"heavy.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","heavy.cpp","-o","heavy"],cwd=work,check=True)
with (work/"templates.txt").open() as f:
    subprocess.run(["./heavy"],stdin=f,cwd=work,check=True,timeout=210)
```
