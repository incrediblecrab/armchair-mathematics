```python
from pathlib import Path
import tempfile, subprocess, time, sys
import numpy as np

work = Path("/home/runner/work/_temp/w/starfill-rcp_ir_v")
if not (work/"experiment.py").is_file():
    work = Path(tempfile.mkdtemp(prefix="starfill-gen-", dir=".")).resolve()
print("workspace", work, flush=True)

# Generate maximal planar supergraphs. Diagonal flips connect the sphere
# triangulations of a fixed order. Edge-deletion enumeration below need not
# assume biconnectivity, or that a conflict is preserved by any intermediate.
gen = r'''
from collections import deque
from pathlib import Path
import numpy as np

def edge(u,v):
    return min(u,v),max(u,v)

def data(n,F):
    opposite={}
    for a,b,c in F:
        for i,j,k in ((a,b,c),(a,c,b),(b,c,a)):
            opposite.setdefault(edge(i,j),[]).append(k)
    rings=[]
    for i in range(n):
        link={j:p for (a,b),p in opposite.items() if i in (a,b) for j in (a+b-i,)}
        a=min(link)
        r=[a, min(link[a])]
        while len(r)<len(link):
            x,y=link[r[-1]]
            r.append(x if x!=r[-2] else y)
        rings.append(r)
    return opposite,rings

def code(n,F):
    _,r=data(n,F)
    deg=list(map(len,r))
    # Cheap isomorphism invariant to restrict the directed root edges.
    prof=[(deg[i],tuple(sorted(deg[j] for j in r[i]))) for i in range(n)]
    root=min(prof)
    roots=[i for i in range(n) if prof[i]==root]
    sec=min(prof[j] for i in roots for j in r[i])
    keys=[]
    # Propagate the orientation consistently across an edge: the successor
    # of the parent at the child is the predecessor of the child at the parent.
    for i in roots:
        for j in r[i]:
            if prof[j]!=sec: continue
            for sign in (-1,1):
                q=[i]
                number={i:0}
                starts={i:(j,sign)}
                key=[]
                for x in q:
                    a,s=starts[x]
                    R=r[x]; p=R.index(a); d=len(R)
                    key.append(d)
                    for h in range(d):
                        y=R[(p+s*h)%d]
                        if y not in number:
                            number[y]=len(q); q.append(y)
                            back=R[(p+s*(h-1))%d]
                            Y=r[y]; b=Y.index(x)
                            sy=1 if Y[(b+1)%len(Y)]==back else -1
                            assert Y[(b+sy)%len(Y)]==back
                            starts[y]=(x,sy)
                        key.append(number[y])
                keys.append(bytes(key))
    return min(keys)

def triangulations(n):
    F={(0,1,2),(0,1,3),(0,2,3),(1,2,3)}
    for v in range(4,n):
        a,b,c=min(F); F.remove((a,b,c))
        F.update(((a,b,v),(a,c,v),(b,c,v)))
    todo=deque([F]); seen={code(n,F)}
    while todo:
        F=todo.popleft()
        opp,_=data(n,F)
        yield sorted(opp)
        for (u,v),(x,y) in opp.items():
            if edge(x,y) in opp: continue
            tri=lambda *t: tuple(sorted(t))
            H=(F-{tri(u,v,x),tri(u,v,y)})|{tri(u,x,y),tri(v,x,y)}
            key=code(n,H)
            if key not in seen:
                seen.add(key); todo.append(H)

def starfile(n,p):
    # All S4-orbits, in reproducibly shuffled order so most existence tests
    # finish in one or two machine words. Failed tests scan ALL the words.
    w=np.zeros((1,1),np.uint8)
    for j in range(1,n):
        m=w.max(axis=1)
        w=np.concatenate([np.column_stack((w[m+1>=c],np.full(np.count_nonzero(m+1>=c),c,np.uint8)))
                          for c in range(4)])
    np.random.default_rng(7461).shuffle(w)
    w=(1<<w).astype(np.uint8)
    pc=np.array([i.bit_count() for i in range(16)],np.uint8)
    width=(len(w)+63)//64
    with p.open('wb') as out:
        for mask in range(1<<n):
            ids=[j for j in range(n) if mask>>j&1]
            passed=(pc[np.bitwise_or.reduce(w[:,ids],axis=1)]>=min(3,len(ids)))
            data=np.packbits(passed,bitorder="little").tobytes()
            out.write(data+b'\0'*(8*width-len(data)))
    return width
'''
(work/"generate.py").write_text(gen)
sys.path.insert(0,str(work))
from generate import triangulations, starfile

cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
const int MAX=11;
int n,W,full,T[MAX],N[MAX],ord[MAX],forwardmask[MAX],indexv[MAX][MAX];
vector<U> table;
vector<U*> row;
U* stars[MAX];
unordered_set<U> neg;
U leaves=0,occ=0;
void rec(int i,U first){
    if(i==n){
        ++leaves;
        if(first) return;
        for(int w=1;w<W;w++){
            U x=stars[0][w];
            for(int j=1;x && j<n;j++) x &= stars[j][w];
            if(x) return;
        }
        // Only connected cores enter the catalog.
        int reach=1;
        for(;;){
            int z=reach;
            for(int a=reach;a;a&=a-1) z |= N[__builtin_ctz(a)];
            if(z==reach) break;
            reach=z;
        }
        if(reach!=full) return;
        ++occ;
        U key=0;
        for(int v=0;v<n;v++) for(int a=N[v]&~((2<<v)-1);a;a&=a-1)
            key |= U(1)<<indexv[v][__builtin_ctz(a)];
        neg.insert(key);
        return;
    }
    int v=ord[i], prev=N[v], f=forwardmask[i];
    for(int s=f;;s=(s-1)&f){
        int m=prev|s;
        if(__builtin_popcount((unsigned)m)>=2){
            N[v]=m;
            for(int a=s;a;a&=a-1) N[__builtin_ctz(a)] |= 1<<v;
            stars[i]=row[m];
            rec(i+1,first & row[m][0]);
            for(int a=s;a;a&=a-1) N[__builtin_ctz(a)] ^= 1<<v;
            N[v]=prev;
        }
        if(!s) break;
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]); W=atoi(argv[2]); full=(1<<n)-1;
    int start=atoi(argv[3]),stop=atoi(argv[4]);
    table.resize((1<<n)*size_t(W));
    ifstream in("star"+to_string(n)+".bin",ios::binary);
    if(!in.read((char*)table.data(),table.size()*8)) return 3;
    row.resize(1<<n);
    for(int m=0;m<=full;m++) row[m]=table.data()+size_t(m)*W;
    int h=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)indexv[i][j]=h++;
    ifstream tri("tri"+to_string(n)+".txt");
    for(int id=0;id<stop;id++){
        for(int i=0;i<n;i++) if(!(tri>>T[i])) return 4;
        if(id<start) continue;
        int left=full;
        for(int i=0;i<n;i++){
            int v=-1,score=10000;
            for(int a=left;a;a&=a-1){
                int j=__builtin_ctz(a);
                int s=3*__builtin_popcount((unsigned)T[j])+__builtin_popcount((unsigned)(T[j]&left));
                if(s<score){score=s;v=j;}
            }
            left^=1<<v;ord[i]=v;forwardmask[i]=T[v]&left;
        }
        rec(0,~U(0));
    }
    string filename="bad"+to_string(n)+"_"+to_string(start)+"_"+to_string(stop)+".txt";
    ofstream out(filename);
    for(U k:neg) out<<k<<"\n";
    cout<<"n "<<n<<" triangulations ["<<start<<","<<stop<<") min-deg2 placements "<<leaves
        <<" connected uncolorable occurrences "<<occ<<" labeled keys "<<neg.size()<<endl;
}
'''
(work/"catalog.cpp").write_text(cpp)
subprocess.run(["g++","-std=c++17","-O3","catalog.cpp","-o","catalog"],cwd=work,check=True)
for n,expect in ((7,5),(8,14),(9,50),(10,233),(11,1249)):
    tic=time.monotonic()
    count=0
    with (work/f"tri{n}.txt").open("w") as out:
        for es in triangulations(n):
            masks=[0]*n
            for i,j in es:
                masks[i]|=1<<j; masks[j]|=1<<i
            print(*masks,file=out); count+=1
    assert count==expect,(n,count,expect)
    width=starfile(n,work/f"star{n}.bin")
    (work/f"width{n}").write_text(str(width))
    print("order",n,"sphere triangulations",count,"orbit blocks",width,
          "setup seconds",round(time.monotonic()-tic,2),flush=True)
    if n<=9:
        subprocess.run(["./catalog",str(n),str(width),"0",str(count)],cwd=work,check=True)
    else:
        z=3 if n==10 else 1
        tic=time.monotonic()
        subprocess.run(["./catalog",str(n),str(width),"0",str(z)],cwd=work,check=True)
        print("catalog pilot seconds",round(time.monotonic()-tic,2),flush=True)
```
