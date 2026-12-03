```python
from itertools import combinations, permutations
from pathlib import Path
from collections import Counter
import ctypes as ct
import tempfile, subprocess, shutil, time
import numpy as np
from scipy.optimize import linprog

# For the 14 remaining seam signatures, seek a probability distribution on
# seam orbits for which EVERY eligible disk accepts strictly more than half
# the mass. Any two such disks share an actual (5:2) seam coloring.
E=([(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+1)%5) for i in range(5)]
   +[(i,5+i) for i in range(5)]+[((i+1)%5,5+i) for i in range(5)]
   +[(5+i,10) for i in range(5)])
nb=[[] for _ in range(11)]
for j,(u,v) in enumerate(E):
    nb[u].append((v,j)); nb[v].append((u,j))
cy={3:[],4:[],5:[]}
for s in range(11):
    def dfs(path,m):
        for v,j in nb[path[-1]]:
            if v==s and len(path)>=3 and path[1]<path[-1]:
                cy[len(path)].append(m|1<<j)
            elif len(path)<5 and v>s and v not in path:
                dfs(path+[v],m|1<<j)
    dfs([s],0)
C=[(1<<i)|(1<<j) for i,j in combinations(range(5),2)]
pal=[[C.index(sum(1<<p[i] for i in range(5) if a>>i&1)) for a in C]
     for p in permutations(range(5))]
states=[]
def gen(s,stab):
    if len(s)==5:
        states.append(s); return
    for j in range(10):
        if all(p[j]>=j for p in stab):
            gen(s+[j],[p for p in stab if p[j]==j])
gen([],pal)
def init(v):
    return '{'+','.join(init(i) if isinstance(i,(list,tuple)) else str(i) for i in v)+'}'
head=('#include <algorithm>\n#include <vector>\n#include <random>\n#include <cstdlib>\n'
      'using namespace std;\n'+''.join(f'const int c{k}[]={init(v)};\n' for k,v in cy.items())
      +f'const int cols[]={init(C)}, states[][5]={init(states)};\n')
cpp=r'''
const int ALL=(1<<25)-1;
int N[4][10],U[4][1024],adj[25];
int pc(int m){return __builtin_popcount((unsigned)m);}
int ix(int m){return __builtin_ctz((unsigned)m);}
struct Box{int a,b,m;};
vector<Box> boxes;
vector<int> st,wt;
int W,foundA,foundM,cursor;
void conflict(int m){
    fill(adj,adj+25,0);
    for(int c:c3){
        int r=c&~m;
        if(pc(r)==2){int x=r&-r,y=r^x;adj[ix(x)]|=y;adj[ix(y)]|=x;}
    }
}
extern "C" int prepare(int A,int B,int M){
    for(int i=0;i<10;i++)for(int j=0;j<10;j++){
        int q=pc(cols[i]&cols[j]),k=1<<j;
        if(q>=1)N[0][i]|=k;
        if(q<=1)N[1][i]|=k;
        if(!q)N[2][i]|=k;
        if(q==1)N[3][i]|=k;
    }
    for(int t=0;t<4;t++)for(int z=1;z<1024;z++)
        U[t][z]=U[t][z&(z-1)]|N[t][ix(z)];
    boxes.clear();cursor=0;
    for(int mask=0;mask<1<<20;mask++){
        int m=(mask<<5)|M,a=A,b=B;bool ok=true;
        for(int c:c3){
            int r=c&~m;
            if(!r){ok=false;break;}
            if(!(r&(r-1)))a|=r;
        }
        if(!ok || (a&b))continue;
        for(int c:c5)if(!(c&~m)){ok=false;break;}
        if(!ok)continue;
        for(int c:c4){
            int r=c&~m;
            if(r && !(r&(r-1)))b|=r;
        }
        if(a&b)continue;
        conflict(m);
        for(int z=a;z;z&=z-1)b|=adj[ix(z)];
        if(!(a&b))boxes.push_back({a,b,m});
    }
    mt19937 rng(A*10000+B*100+M);
    shuffle(boxes.begin(),boxes.end(),rng);
    return boxes.size();
}
bool ext(int a,int b,int m,int s){
    const int *S=states[s];
    int h[5],r[5],pole[5];
    auto T=[&](int j){int bit=1<<j;return (a&bit)?0:(b&bit)?1:(m&bit)?2:3;};
    for(int i=0;i<5;i++){
        h[i]=N[T(10+i)][S[i]]&N[T(15+i)][S[(i+1)%5]];
        if(!h[i])return false;
        r[i]=T(5+i);pole[i]=T(20+i);
    }
    for(int p=0;p<10;p++){
        int d[5],j=0;bool live=true;
        for(int i=0;i<5;i++){
            d[i]=h[i]&N[pole[i]][p];
            if(!d[i]){live=false;break;}
            if(pc(d[i])<pc(d[j]))j=i;
        }
        if(!live)continue;
        for(int f=d[j];f;f&=f-1){
            int z=f&-f,q=z;
            for(int k=1;k<5 && q;k++){
                int i=(j+k)%5;
                q=U[r[(i+4)%5]][q]&d[i];
            }
            if(q&N[r[(j+4)%5]][ix(z)])return true;
        }
    }
    return false;
}
bool passes(int a,int b,int m){
    int good=0,bad=0;
    for(unsigned i=0;i<st.size();i++){
        if(ext(a,b,m,st[i])){good+=wt[i];if(2*good>W)return true;}
        else{bad+=wt[i];if(2*bad>=W)return false;}
    }
    abort();
}
bool every(int a,int b,int m){
    if(passes(a,b,m))return true;
    int opt=ALL&~(a|b|m);
    if(!opt || !passes(a,b|opt,m)){foundA=a;foundM=m;return false;}
    int best=-1,j=-1;
    for(int z=opt;z;z&=z-1){
        int i=ix(z),deg=pc(adj[i]&opt);
        if(deg>best){best=deg;j=i;}
    }
    return every(a|(1<<j),b|adj[j],m) && every(a,b|(1<<j),m);
}
extern "C" int separate(int n,int *ids,int *weights,int *answer){
    st.assign(ids,ids+n);wt.assign(weights,weights+n);W=0;
    for(int w:wt)W+=w;
    for(unsigned k=0;k<boxes.size();k++){
        Box x=boxes[cursor];cursor=(cursor+1)%boxes.size();
        conflict(x.m);
        if(!every(x.a,x.b,x.m)){
            answer[0]=foundA;answer[1]=foundM;return k+1;
        }
    }
    return 0;
}
extern "C" void table(int a,int m,int n,int*ids,int*out){
    for(int i=0;i<n;i++)out[i]=ext(a,ALL&~(a|m),m,ids[i]);
}
'''
remaining="22266 22626 22446 22464 24446 44446 22222 22224 22244 22424 22444 24244 24444 44444".split()
def text(a,m):
    return ''.join('6' if m>>j&1 else '2' if a>>j&1 else '4' for j in range(25))
def pair_ok(a,b):
    # Independent verifier for GLOBAL odd girth, using the expanded graph:
    # odd return to the start in its parity double cover.
    import networkx as nx
    G=nx.Graph()
    v=17
    for side,d in enumerate((a,b)):
        for j,(s,t) in enumerate(E):
            if side and j<5: continue
            if side: s,t=(s if s<5 else s+6),(t if t<5 else t+6)
            for L in (int(d[j]),7-int(d[j])):
                route=[s]+list(range(v,v+L-1))+[t];v+=L-1
                nx.add_path(G,route)
    H=nx.Graph()
    for s,t in G.edges:
        H.add_edge((s,0),(t,1));H.add_edge((s,1),(t,0))
    return nx.check_planarity(G)[0],min(nx.shortest_path_length(H,(s,0),(s,1)) for s in G)
def arr(xs): return np.ascontiguousarray(xs,dtype=np.int32)
ptr=np.ctypeslib.ndpointer(dtype=np.int32,ndim=1,flags='C_CONTIGUOUS')
start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"maj.cpp").write_text(head+cpp)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17","-fPIC","-shared",str(p/"maj.cpp"),"-o",str(p/"maj.so")],check=True)
    lib=ct.CDLL(str(p/"maj.so"))
    lib.prepare.argtypes=[ct.c_int]*3
    lib.separate.argtypes=[ct.c_int,ptr,ptr,ptr]
    lib.table.argtypes=[ct.c_int,ct.c_int,ct.c_int,ptr,ptr]
    lib.table.restype=None
    summary={}
    for sig in remaining:
        if time.monotonic()-start>252: break
        sb=[int(t) for t in sig]
        ids=arr([i for i,s in enumerate(states) if all(
            (C[s[j]]&C[s[(j+1)%5]]).bit_count() in {2:(1,2),4:(0,1),6:(0,)}[x]
            for j,x in enumerate(sb))])
        n=len(ids)
        masks=[sum(1<<i for i,v in enumerate(sb) if v==x) for x in (2,4,6)]
        boxct=lib.prepare(*masks)
        rows=[]; examples=[]; calls=0
        # The LP only proposes a distribution. Certification always uses
        # integer weights and strict integer inequalities on every unit box.
        rng=np.random.default_rng(int(sig))
        pref=rng.uniform(0,1e-6,n)
        t0=time.monotonic()
        while True:
            if rows:
                A=np.array(rows,dtype=float)
                opt=linprog(np.r_[pref,-1.0],A_ub=np.c_[-A,np.ones(len(A))],
                            b_ub=np.zeros(len(A)),A_eq=np.r_[np.ones(n),0][None,:],
                            b_eq=[1],bounds=(0,1),method="highs")
                assert opt.success
                q=opt.x[:-1]
                if (A@q).min()<=0.500001:
                    summary[sig]="no majority certificate found"
                    print(sig,summary[sig],"training disks",len(rows),"LP value",opt.x[-1],flush=True)
                    break
            else:
                q=np.ones(n)/n
            w=arr(np.rint(q*100000))
            # Try small integer weights first when they still separate the
            # training examples. This reduces both support and run time.
            for scale in (1,2,3,4,5,7,9,13,21,35,63,127,255):
                z=arr(np.rint(q*scale))
                if z.sum() and (not rows or np.all(2*(A@z)>z.sum())):
                    w=z;break
            idx=np.flatnonzero(w)[np.argsort(-w[w>0],kind="stable")]
            assert len(idx)>0
            answer=arr([0,0])
            k=lib.separate(len(idx),arr(ids[idx]),arr(w[idx]),answer)
            calls+=k or boxct
            if not k:
                summary[sig]="CERTIFIED"
                cert=[([C[j] for j in states[int(ids[i])]],int(w[i])) for i in idx]
                print(sig,"CERTIFIED majority; boxes",boxct,"training disks",len(rows),
                      "box visits",calls,"integer seam measure",cert,flush=True)
                break
            a,m=map(int,answer); tab=arr(np.zeros(n));lib.table(a,m,n,ids,tab)
            assert 2*int(tab@w)<=int(w.sum()) and not any(np.array_equal(tab,r) for r in rows)
            disjoint=next((i for i,r in enumerate(rows) if not (tab&r).any()),None)
            if disjoint is not None or not tab.any():
                other=examples[disjoint] if disjoint is not None else (a,m)
                d,e=text(a,m),text(*other)
                print(sig,"DISJOINT INTEGRAL TABLES",d,e,"planar/odd girth",pair_ok(d,e),flush=True)
                summary[sig]="integral obstruction; rational LP needed"
                break
            rows.append(tab);examples.append((a,m))
            if time.monotonic()-t0>34 or time.monotonic()-start>255:
                summary[sig]="budget";print(sig,"budget; training disks",len(rows),"box visits",calls,flush=True)
                break
    print("summary",dict(Counter(summary.values())),"elapsed",round(time.monotonic()-start,1),flush=True)
```
