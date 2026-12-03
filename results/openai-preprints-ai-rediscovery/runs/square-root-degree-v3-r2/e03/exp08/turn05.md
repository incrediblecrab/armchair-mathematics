```python
from itertools import product
from math import comb, prod
from collections import Counter
import subprocess, tempfile, time
from pathlib import Path
import numpy as np
import sympy as sp

start=time.monotonic()
cells=list(product(range(10),range(7)))
def rot(p): return p[1:]+p[:1]
def canon(p): return min(p,rot(p),rot(rot(p)))
pts=[p for p in product(list(product(range(4),range(3))),repeat=3) if p==canon(p)]
def shape(p): return tuple(map(sum,zip(*p)))
def size(p): return len({p,rot(p),rot(rot(p))})*prod(comb(3,a)*comb(2,b) for a,b in p)
w=list(map(size,pts))
ci=[cells.index(shape(p)) for p in pts]
groups=[[r for r,c in enumerate(ci) if c==i] for i in range(70)]
vol=np.array([sum(w[r] for r in G) for G in groups])
def subset(rs):
    t=1
    for r in rs:t|=t<<w[r]
    return t
bit=[subset(G) for G in groups]
omit=[subset(r for r in groups[ci[i]] if r!=i) for i in range(584)]
opts={p:[j for j in range(vol[i]+1) if bit[i]>>j&1] for i,p in enumerate(cells)}
ways=[]
for i,G in enumerate(groups):
    t=[1]+[0]*int(vol[i])
    for r in G:
        for j in range(len(t)-1,w[r]-1,-1):t[j]+=t[j-w[r]]
    ways.append(t)
def edge(axis):
    ps=[(j,0) for j in range(10)] if axis==0 else [(0,j) for j in range(7)]
    ix=sorted(range(len(ps)),key=lambda i:len(opts[ps[i]]))[:6]
    V=sp.Matrix([[int(vol[cells.index(p)])*j**d for d in range(6)] for j,p in enumerate(ps)])
    L=V*V[ix,:].inv()
    den=int(sp.ilcm(*(a.q for a in L)))
    A=np.array(L*den,dtype=np.int64)
    ret=[]
    for q in product(*(opts[ps[j]] for j in ix)):
        v=A@q
        if not np.any(v%den) and all(t in opts[p] for t,p in zip(v//den,ps)):ret.append(v//den)
    return ret
ux,uy=edge(0),edge(1)
mons=[(a,b) for a in range(6) for b in range(6-a)]
nodes=[([0,9,1,8,2,7][a],[0,6,1,5,2,4][b]) for a,b in mons]
def ev(ps):return sp.Matrix([[int(vol[cells.index((x,y))])*x**a*y**b for a,b in mons] for x,y in ps])
L=ev(cells)*ev(nodes).inv()
assert all(x.q==1 for x in L)
L=np.array(L,dtype=np.int64)
bd=[p for p in nodes if p[0] in (0,9) or p[1] in (0,6)]
inter=[p for p in nodes if p not in bd]
bound=set()
for a,b in product(ux,repeat=2):
    for c in uy:
        if (a[0],b[0])!=(c[0],c[6]):continue
        for d in uy:
            if (a[9],b[9])!=(d[0],d[6]):continue
            bound.add(tuple(a[x] if y==0 else b[x] if y==6 else (c if x==0 else d)[y] for x,y in bd))
base=np.array(sorted(bound))@L[:,[nodes.index(p) for p in bd]].T
diff=np.array(list(product(*(opts[p] for p in inter))))@L[:,[nodes.index(p) for p in inter]].T
ok=np.zeros((70,max(vol)+1),dtype=bool)
for i,p in enumerate(cells):ok[i,opts[p]]=True
profiles=[]
V=np.array([[1,9-2*j,6-2*k] for j,k in cells])
for delta in diff:
    ns=base+delta
    ns=ns[np.all((ns>=0)&(ns<=vol),axis=1)]
    for n in ns[np.all(ok[np.arange(70),ns],axis=1)]:
        co=(vol-2*n)@V
        if min(co)>=0:
            assert not np.any(co%2048)
            profiles.append((tuple(map(int,co//2048)),n))
assert len(profiles)==21

# Work over a prime > 32. An orbit table of bits passing the degree-five
# equations modulo this prime has all its sixth face differences equal to
# zero over Z: their absolute values are at most 32.
P0=65521
subs=[p for p in pts if sum(shape(p))<=5]
orbs=[{s,rot(s),rot(rot(s))} for s in subs]
def value(p,R):
    return sum(prod(comb(a,c)*comb(b,d) for (a,b),(c,d) in zip(p,r)) for r in R)
D=np.array([[value(p,R) for R in orbs] for p in pts],dtype=np.int64)
E0=np.vstack([np.array(w)[G]@D[G] for G in groups]+[D])
pair0=[pts.index(canon(tuple((a,0) for a,b in p))) for p in pts]
trip0=[pts.index(canon(tuple((0,b) for a,b in p))) for p in pts]

cpp=r'''
#include <iostream>
#include <vector>
#include <array>
#include <bitset>
#include <algorithm>
#include <chrono>
using namespace std;
constexpr int P=65521;
struct Row {int c,w,g,t,b0,t0; vector<pair<int,int>> terms;};
struct Group {int g; vector<int> rows; bitset<2521> future;};
vector<Row> R(584); vector<vector<Group>> stages;
int d,assigns[122],val[584]; unsigned long long nodes=0,total=0,both=0;
chrono::steady_clock::time_point deadline; bool aborted=false;
void dfs(int t,array<int,70> rem){
    if(aborted)return;
    if((++nodes&65535)==0 && chrono::steady_clock::now()>deadline){aborted=true;return;}
    for(auto &G:stages[t]){
        int &v=rem[G.g];
        for(int i:G.rows){
            auto &r=R[i]; int z=r.c;
            for(auto [j,k]:r.terms)z+=assigns[j]*k;
            z%=P; if(z>1)return;
            val[i]=z; v-=z*r.w;
        }
        if(v<0 || !G.future[v])return;
    }
    if(t==d){
        ++total; bool b=false,a=false;
        for(auto &r:R) {int i=&r-R.data(); b|=val[i]!=val[r.b0]; a|=val[i]!=val[r.t0];}
        both+=b&&a;
        return;
    }
    assigns[t]=0;dfs(t+1,rem);assigns[t]=1;dfs(t+1,rem);
}
int main(){
    int secs;cin>>d>>secs; stages.resize(d+1);
    array<int,70> rem; for(int &v:rem)cin>>v;
    for(auto &r:R){
        cin>>r.g>>r.w>>r.b0>>r.t0>>r.c; r.t=0;
        for(int j=0,k;j<d;j++){cin>>k;if(k){r.t=j+1;r.terms.emplace_back(j,k);}}
    }
    for(int g=0;g<70;g++){
        bitset<2521> B; B[0]=1;
        for(int t=d;t>=0;t--){
            Group G;G.g=g;G.future=B;
            for(int i=0;i<584;i++)if(R[i].g==g && R[i].t==t){
                G.rows.push_back(i); B|=B<<R[i].w;
            }
            if(!G.rows.empty())stages[t].push_back(move(G));
        }
    }
    deadline=chrono::steady_clock::now()+chrono::seconds(secs);
    dfs(0,rem);cout<<!aborted<<" "<<total<<" "<<both<<" "<<nodes<<"\n";
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    (path/'s.cpp').write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3',str(path/'s.cpp'),'-o',str(path/'s')],check=True)
    total=Counter()
    for ix,(co,n) in enumerate(sorted(profiles,key=lambda x:(x[0],tuple(x[1])),reverse=True)):
        rhs=dict(enumerate(map(int,n)))
        for r in range(584):
            z=int(n[ci[r]])
            z0=bool(omit[r]>>z&1)
            z1=z>=w[r] and bool(omit[r]>>(z-w[r])&1)
            assert z0 or z1
            if z0!=z1:rhs[70+r]=int(z1)
        order=sorted(range(70),key=lambda j:(ways[j][n[j]],-len(groups[j])))
        ids=list(rhs)+[70+r for j in order for r in groups[j] if 70+r not in rhs]
        E=E0%P0
        piv=[]
        for i in ids:
            t=len(piv)
            if t==121:break
            nz=np.flatnonzero(E[i,t:])
            if not len(nz):continue
            h=t+nz[0]
            if h!=t:E[:,[t,h]]=E[:,[h,t]]
            v=E[i].copy()
            col=(E[:,t]*pow(int(v[t]),-1,P0))%P0
            v[t]=0
            E=(E-col[:,None]*v)%P0
            E[:,t]=col
            piv.append(i)
        assert len(piv)==121
        k=sum(i in rhs for i in piv)
        const=(E[:,:k]@np.array([rhs[i] for i in piv[:k]]))%P0
        known=list(rhs)
        assert not E[known,k:].any()
        if any(const[i]!=rhs[i] for i in known):
            print(co,"linear contradiction",flush=True)
            continue
        d=121-k
        budget=max(1,min(35,int((276-(time.monotonic()-start))/(21-ix))))
        inp=[f'{d} {budget}', ' '.join(map(str,n))]
        for r in range(584):
            inp.append(' '.join(map(str,[ci[r],w[r],pair0[r],trip0[r],const[70+r],*E[70+r,k:]])))
        out=subprocess.check_output([str(path/'s')],input=('\n'.join(inp)+'\n').encode()).decode().split()
        done,count,both,vis=map(int,out)
        print(co,"free",d,"complete",done,"actual",count,"both types essential",both,"nodes",vis,flush=True)
        total['unfinished']+=1-done
        total['aligned']+=count
        total['unaligned_included']+=count*(2**sum(c!=0 for c in co))
        total['all_16_essential_including_unaligned']+=both*(2**sum(c!=0 for c in co))
    print("totals",dict(total))
```
