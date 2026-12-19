```python
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
import ctypes as ct
import shutil, subprocess, tempfile, time
import numpy as np
from scipy.optimize import linprog

# Count ordered labeled gluings, and check independently whether local
# eligibility suffices for global eligibility on this particular core.
counts = dict(
    zip("66666 26666 46666 22666 24666 26266 26466 44666 46466 22266 22466 22626 22646 24266 24466 24626 24646 24664 26446 44466 44646 22226 22246 22426 22446 22464 24246 24426 24446 24464 44446 22222 22224 22244 22424 22444 24244 24444 44444".split(),
        [0,27168646,30892399,36645020,41695751,36677193,41709369,47393262,
         47428511,49432671,56242936,49466201,56251739,56274787,63965582,
         56283910,64005367,63992639,63978598,72706911,72753400,66668382,
         75857897,75896144,86271456,86311508,86356949,86317041,98117178,
         98160670,111528141,89860478,102295297,116339031,116451449,
         132310478,132438767,150474919,170967144]))
def orbit(s):
    return {t[i:]+t[:i] for t in (s,s[::-1]) for i in range(5)}
assert sum(len(orbit(s)) for s in counts)==243
assert sum(len(orbit(s))*n for s,n in counts.items())==17767444662
print("Ordered, labeled, seam-matching pairs over all types:",
      sum(len(orbit(s))*n*n for s,n in counts.items()),flush=True)
def edge(u,v): return tuple(sorted((u,v)))
E=([edge(i,(i+1)%5) for i in range(5)]+[edge(5+i,5+(i+1)%5) for i in range(5)]
   +[edge(i,5+i) for i in range(5)]+[edge((i+1)%5,5+i) for i in range(5)]
   +[edge(5+i,10) for i in range(5)])
v2=lambda i:i if i<5 else i+6
L=set(E); R={edge(v2(u),v2(v)) for u,v in E}
nb=[[] for i in range(17)]
for u,v in L|R: nb[u].append(v); nb[v].append(u)
cy={3:[],4:[],5:[]}; checks=Counter()
for start in range(17):
    def dfs(p):
        for v in nb[p[-1]]:
            if v==start and len(p)>=3 and p[1]<p[-1]:
                n=len(p); es=[edge(p[i],p[(i+1)%n]) for i in range(n)]
                if all(e in L for e in es):
                    cy[n].append(sum(1<<E.index(e) for e in es))
                if all(e in L for e in es) or all(e in R for e in es): continue
                # Enumerate EVERY positive path-length word with short odd sum.
                for lens in product(range(1,7-n),repeat=n):
                    if sum(lens) not in (3,5): continue
                    ok=False
                    for i in range(n):
                        if lens[i]!=1 or lens[(i+1)%n]!=1: continue
                        x,y=p[i],p[(i+2)%n]
                        if edge(x,y) not in L&R: continue
                        for D,O in ((L,R),(R,L)):
                            if es[i] not in D-O or es[(i+1)%n] not in D-O: continue
                            if all(es[(i+j)%n] in O for j in range(2,n)): ok=True
                    # The unit-unit excursion forces x=2 on its seam chord:
                    # otherwise the chord's odd member has length 1 or 3.
                    # Replace the excursion by the length-2 seam path. The
                    # other disk would contain an odd closed walk of length <=5.
                    assert ok,(p,lens)
                    checks[n]+=1
            elif len(p)<5 and v>start and v not in p:
                dfs(p+[v])
    dfs([start])
assert [len(x) for x in cy.values()]==[15,20,42]
print("Global short odd crossing words ruled out by same-length seam shortcut:",dict(checks),flush=True)

# Check the local unit-mask pruning rules against the path lengths themselves.
for n in (3,4,5):
    for a in product((2,4,6),repeat=n):
        shortest=min(sum(y) for y in product(*[(x,7-x) for x in a]) if sum(y)%2)
        u=a.count(6)
        bad=(n==3 and (u==3 or (u==2 and 4 in a) or (u==1 and a.count(2)==2))
             or n==4 and u==3 and 2 in a or n==5 and u==5)
        assert bad==(shortest<7)

# Re-run the end of the truncated majority-certificate search. Output ONLY
# the support size, total integer weight and SHA-256, not a long orbit list.
C=[(1<<i)|(1<<j) for i,j in combinations(range(5),2)]
pal=[[C.index(sum(1<<p[i] for i in range(5) if a>>i&1)) for a in C]
     for p in permutations(range(5))]
states=[]
def gen(s,H):
    if len(s)==5: states.append(s); return
    for j in range(10):
        if all(p[j]>=j for p in H):
            gen(s+[j],[p for p in H if p[j]==j])
gen([],pal)
def init(v):
    return '{'+','.join(init(i) if isinstance(i,list) else str(i) for i in v)+'}'
head=('#include <algorithm>\n#include <vector>\n#include <random>\n#include <cstdlib>\n'
      'using namespace std;\n'+''.join(f'const int c{k}[]={init(v)};\n' for k,v in cy.items())
      +f'const int cols[]={init(C)},states[][5]={init(states)};\n')
cpp=r'''
const int ALL=(1<<25)-1;
int N[4][10],U[4][1024],adj[25],W,foundA,foundM,cursor;
int pc(int m){return __builtin_popcount((unsigned)m);}
int ix(int m){return __builtin_ctz((unsigned)m);}
struct Box{int a,b,m;};
vector<Box> boxes;
vector<int> st,wt;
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
import hashlib
def arr(x):return np.ascontiguousarray(x,dtype=np.int32)
ptr=np.ctypeslib.ndpointer(dtype=np.int32,ndim=1,flags="C_CONTIGUOUS")
# Signatures after the truncation point first.
todo="44444 24444 24244 22444 22424".split()
done=[]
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
    for sig in todo:
        sb=list(map(int,sig))
        ids=arr([i for i,s in enumerate(states) if all(
            (C[s[j]]&C[s[(j+1)%5]]).bit_count() in {2:(1,2),4:(0,1),6:(0,)}[x]
            for j,x in enumerate(sb))])
        n=len(ids)
        boxct=lib.prepare(*[sum(1<<i for i,v in enumerate(sb) if v==x) for x in (2,4,6)])
        rows=[]; examples=[]
        pref=np.random.default_rng(int(sig)).uniform(0,1e-6,n)
        t0=time.monotonic()
        while True:
            if time.monotonic()-start>267 or time.monotonic()-t0>60:
                print(sig,"unfinished",len(rows),"training disks",flush=True);break
            if rows:
                A=np.array(rows,dtype=float)
                opt=linprog(np.r_[pref,-1.0],A_ub=np.c_[-A,np.ones(len(A))],
                            b_ub=np.zeros(len(A)),A_eq=np.r_[np.ones(n),0][None,:],
                            b_eq=[1],bounds=(0,1),method="highs")
                assert opt.success
                q=opt.x[:-1]
                if (A@q).min()<=0.500001:
                    print(sig,"majority search stalled",len(rows),opt.x[-1],flush=True);break
            else:
                q=np.ones(n)/n
            w=arr(np.rint(q*100000))
            for scale in (1,2,3,4,5,7,9,13,21,35,63,127,255):
                z=arr(np.rint(q*scale))
                if z.sum() and (not rows or np.all(2*(A@z)>z.sum())): w=z;break
            idx=np.flatnonzero(w);idx=idx[np.argsort(-w[idx],kind="stable")]
            assert len(idx)>0
            answer=arr([0,0]);k=lib.separate(len(idx),arr(ids[idx]),arr(w[idx]),answer)
            if not k:
                done.append(sig)
                meas=' '.join(f'{int(ids[i])}:{int(w[i])}' for i in sorted(idx))
                print(sig,"CERTIFIED","boxes",boxct,"orbits",n,"support",len(idx),
                      "total weight",int(w.sum()),"training",len(rows),"seconds",round(time.monotonic()-t0,1),
                      "measure",meas if len(idx)<=45 else hashlib.sha256(meas.encode()).hexdigest(),flush=True)
                break
            a,m=map(int,answer);tab=arr(np.zeros(n));lib.table(a,m,n,ids,tab)
            assert 2*int(tab@w)<=int(w.sum()) and not any(np.array_equal(tab,r) for r in rows)
            j=next((j for j,r in enumerate(rows) if not (tab&r).any()),None)
            if j is not None or not tab.any():
                def word(a,m):return ''.join('6' if m>>i&1 else '2' if a>>i&1 else '4' for i in range(25))
                print(sig,"no integral match",word(a,m),word(*(examples[j] if j is not None else (a,m))),flush=True)
                break
            rows.append(tab);examples.append((a,m))
print("Completed final majority cases",done,"elapsed seconds",round(time.monotonic()-start,1),flush=True)
```
