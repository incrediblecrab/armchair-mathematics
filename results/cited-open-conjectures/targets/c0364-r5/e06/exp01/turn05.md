```python
from itertools import combinations, product
from functools import cache
from fractions import Fraction
from math import lcm
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess
import numpy as np
from scipy.optimize import linprog

V = [(i,j) for i in range(9) for j in range(9-i)]
idx = {v:i for i,v in enumerate(V)}
eye = np.eye(45,dtype=np.int64)
def add(a,b,k=1): return tuple(x+k*y for x,y in zip(a,b))
dirs = [(1,0),(0,1),(-1,1),(-1,0)]
rh = []
for a,b in zip(dirs,dirs[1:]):
    for v in V:
        q = [add(v,a),add(v,b),v,add(add(v,a),b)]
        if all(x in idx for x in q): rh.append([idx[x] for x in q])
R = np.array([eye[a]+eye[b]-eye[c]-eye[d] for a,b,c,d in rh])
corners = [(0,0),(8,0),(0,8)]
along = [(1,0),(-1,1),(0,-1)]
inward = [(0,1),(-1,0),(1,-1)]
side = [[idx[add(c,u,j)] for j in range(9)] for c,u in zip(corners,along)]
D = np.array([np.diff(eye[s],axis=0) for s in side])
G = D[:,:-1]-D[:,1:]
E0 = eye[[idx[(0,0)],idx[(1,0)],idx[(0,1)]]]
edges = np.zeros((3,128,29,2),dtype=int)
for t,w in product(range(3),range(128)):
    a = pos = 0
    for b in range(1,9):
        if b<8 and not (w>>(b-1)&1): continue
        for h in range(1,b-a):
            for j in range(a,b-h):
                x = add(add(corners[t],along[t],j),inward[t],h)
                edges[t,w,pos] = idx[x],idx[add(x,along[t])]
                pos += 1
        a=b
def init(x): return str(x.tolist()).replace("[","{").replace("]","}")
cpp = r'''
#include <cstdio>
#include <cstring>
int ed[3][128][29][2]=ED, rh[84][4]=RH, bd[3][9]=BD;
struct UF{
 int p[45];UF(){for(int i=0;i<45;i++)p[i]=i;}
 int root(int i){while(i!=p[i]){p[i]=p[p[i]];i=p[i];}return i;}
 void join(int i,int j){i=root(i);j=root(j);p[j]=i;}
 void apply(int t,int w){for(auto &e:ed[t][w]){if(!e[0]&&!e[1])break;join(e[0],e[1]);}}
};
int main(){
 UF base;for(auto &s:bd)for(int j:s)base.join(0,j);
 for(int a=0;a<128;a++){UF A=base;A.apply(0,a);
 for(int b=a;b<128;b++){UF B=A;B.apply(1,b);
 for(int c=a;c<128;c++){if(c==a && b!=a)continue;UF C=B;C.apply(2,c);
 int anchor=C.root(0),d=0,l[45],lab[45]={};
 for(int i=0;i<45;i++){int j=C.root(i);if(j!=anchor&&!lab[j])lab[j]=++d;l[i]=lab[j];}
 if(d!=2)continue;
 int n[84][3]={};for(int i=0;i<84;i++)for(int j=0;j<4;j++)n[i][l[rh[i][j]]]+=(j<2?1:-1);
 int moves=0;for(int x=-3;x<=3 && moves<3;x++)for(int y=-3;y<=3 && moves<3;y++){
 if(!x&&!y)continue;bool ok=true;for(auto &v:n)if(v[1]*x+v[2]*y < -1){ok=false;break;}moves+=ok;}
 if(moves<3){printf("%d %d %d",a,b,c);for(int i:l)printf(" %d",i);puts("");}
 }}}
}
'''.replace("ED",init(edges)).replace("RH",init(np.array(rh))).replace("BD",init(np.array(side)))
with TemporaryDirectory() as td:
    f=Path(td)/"test.cc"; f.write_text(cpp)
    exe=str(Path(td)/"test")
    subprocess.run(["c++","-O3","-std=c++17",str(f),"-o",exe],check=True)
    records=[list(map(int,s.split())) for s in subprocess.check_output([exe],text=True).splitlines()]

def rev(w): return int(f"{w:07b}"[::-1],2)
def orbit(t):
    u=tuple(map(rev,t[::-1]))
    return {z[i:]+z[:i] for z in (t,u) for i in range(3)}
records=[(tuple(r[:3]),np.array(r[3:])) for r in records if tuple(r[:3])==min(orbit(tuple(r[:3])))]
print("exceptional plane patterns:",len(records),"dihedral representatives,",sum(len(orbit(w)) for w,l in records),"ordered",flush=True)

@cache
def lr2(p,q,v):
    if any(x>y for x,y in zip(p,v)) or any(x>y for x,y in zip(q,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i],p[i],-1)]
    counts=[0]*len(q); val={}; hits=0
    def rec(k):
        nonlocal hits
        if k==len(cells): hits+=1; return
        i,j=cells[k]
        for x in range(val.get((i-1,j),-1)+1,val.get((i,j+1),i)+1):
            if counts[x]>=q[x] or x and counts[x]>=counts[x-1]:continue
            val[i,j]=x;counts[x]+=1
            rec(k+1)
            counts[x]-=1;del val[i,j]
            if hits==2:return
    rec(0);return hits

H=[]
for r in range(1,8):
    size={}
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        size.setdefault(sum(p),[]).append((list(I),p))
    for a,L in size.items():
        for b,Q in size.items():
            for I,p in L:
                for J,q in Q:
                    for K,t in size.get(a+b,()):
                        if lr2(p,q,t)==1:
                            H.append(D[0,I].sum(0)+D[1,J].sum(0)+D[2,[7-k for k in K]].sum(0))
H=np.array(H)
assert len(H)==8499
def integralize(v):
    f=[Fraction(float(x)).limit_denominator(100000) for x in v]
    den=lcm(*(x.denominator for x in f))
    z=[x.numerator*(den//x.denominator) for x in f]
    return np.array(z,dtype=object if den>10**10 or max(map(abs,z),default=0)>10**12 else np.int64),den

proofs=Counter(); outcomes=Counter(); examples={}
for w,label in records:
    weight=len(orbit(w))
    proj=R@np.array([label==1,label==2],dtype=int).T
    nonconst=(proj!=0).any(1)
    gaps=np.array([bool(v>>j&1) for v in w for j in range(7)])
    g=G.reshape(21,45)
    E=np.vstack([E0,g[~gaps]])
    A0=np.vstack([R,g[gaps]])
    b0=np.r_[nonconst.astype(int),np.ones(sum(gaps),dtype=int)]
    active=set()
    def solve(blocks):
        extra=[-R[j] for j,cap in blocks]
        while True:
            kk=sorted(active)
            A=np.vstack([A0,*extra,H[kk]])
            b=np.r_[b0,[-cap for j,cap in blocks],np.ones(len(kk),dtype=int)].astype(int)
            # Phase I; a positive optimum gives an exact Farkas test below.
            q=linprog(np.r_[np.zeros(45),1.],
                      A_ub=np.column_stack([-A,-np.ones(len(A))]),b_ub=-b,
                      A_eq=np.column_stack([E,np.zeros(len(E))]),b_eq=np.zeros(len(E)),
                      bounds=[(None,None)]*45+[(0,None)],method="highs-ds")
            assert q.success,q.message
            if q.fun>1e-7:
                z,_=integralize(np.r_[-q.ineqlin.marginals,q.eqlin.marginals])
                y,e=z[:len(A)],z[len(A):]
                assert min(y)>=0 and y@b>0 and not np.any(y@A+e@E)
                proofs["exact Farkas"]+=1
                return None
            x,den=integralize(q.x[:45])
            assert not np.any(E@x) and np.all(A@x>=b*den)
            v=H@x
            bad=np.flatnonzero(v<den)
            if not len(bad):
                proofs["exact primal"]+=1
                return x,den
            chosen=bad[np.argsort(v[bad],kind="stable")[:24]]
            assert not active.intersection(map(int,chosen))
            active.update(map(int,chosen))
    base=solve(())
    if base is None:
        outcomes["no strict two-dimensional realization"]+=weight
        continue
    candidates=[]
    guaranteed=[]
    for move in product(range(-3,4),repeat=2):
        if move==(0,0): continue
        delta=proj@move
        blockers=tuple((int(j),int(-delta[j]-1)) for j in np.flatnonzero(delta < -1))
        if not blockers:guaranteed.append(move)
        else:candidates.append((move,blockers,delta))
    assert len(guaranteed)==2
    # All other tested moves must be blocked if the anchor is one of only three hives.
    def branch(sol,blocks):
        x,den=sol
        sx=R@x
        possible=[opts for _,opts,delta in candidates if np.all(sx+den*delta>=0)]
        if not possible:return sol
        for opt in min(possible,key=len):
            nxt=blocks+(opt,)
            val=solve(nxt)
            if val is not None:
                survive=branch(val,nxt)
                if survive is not None:return survive
        return None
    ans=branch(base,())
    key="strict plane, fourth hive forced" if ans is None else "rational blocking system survives"
    outcomes[key]+=weight
    if key not in examples:
        examples[key]=w
        print(key,"representative",w,"two guaranteed moves",guaranteed,flush=True)
        if ans is not None:
            x,den=ans
            print("blocking LP hive in vertex order (i,j), i then j ascending:",list(map(int,x)),"/",den,flush=True)
print("ordered patterns",dict(outcomes),"exact LP checks",dict(proofs),flush=True)
```
