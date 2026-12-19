```python
import base64, itertools as it, time, zlib
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

blobs = [
    "c-muNK!E@M85jTu2?75",
    "c-m!9!41PO2&5BOsOsB8@bJ@9Sb1g)#wR{g8>&VkaF>G|5Sh_=x)9wXuz$n5*2FTMF62BR*FahK%lzxTR^3?DYbz1CLls`(dE@ZAJQnBSeQ}s!?dY3)*zC<4U*j6kmDkkm!0xjT>#tlASA2Hm^bhu^-y1avzfGESsT})uxkudFtTH@=pLwk01Ni~8PFxN",
    "c-mc1O|Hfu2&6H_rD>Y3Jp>Dvo`Q7gF<g4|d7!oJ_aGxb0^$&vq<z8!phtk;=(TS?B}KfEEK}tY!(FX&vE3MN6wYk8@8b)0mT4*>w6<PoBeP=h-=1%`;jNqg=%tGS<q@;nH^jpsvRZcH#UqOPr`mn9cLN0%Lhx2^IlZ?UKWo`7*erb|{OH(Sh3uGn2m8U)_GR_UE^b-uz8wFrZtnS4Xx=!>0kP>uEld_Ji@n9hRettp!ERoC*<Z2t4E`41?Gd60bcOdi-ETn7=+_13lq2VWaWBdZm3Yt{D~Bi5C>ArMs}}05Hz;bYm-+RIu6NBb5)MT=4ip@vn9qCB6GczKiSs-yi;ATE=B1isw-~I`cuXXn&!w0jeaUKj$@)(qnoMu$$iOxhv2)o`H5sC(p6(20CBXc(%b&5xGfVLY8rL)!"
]
tables=[]; groups=[]
for j,s in enumerate(blobs):
    b=zlib.decompress(base64.b85decode(s))
    z=[int.from_bytes(b[i:i+16],"little") for i in range(0,len(b),16)]
    groups.append(list(range(len(tables),len(tables)+len(z))))
    tables+=z
assert list(map(len,groups))==[1,27,55]
# One shared five-spoke layout adversary. Its clauses quantify over ALL
# sign and cleanliness assignments simultaneously, not just SAT samples.
t0=time.monotonic()
i=np.arange(1024,dtype=np.int16)
# Fix the outer right low at vertex zero to A, by global low exchange.
sign=i[i%2==0];clean=i
state=[]
for v in range(5):
    def ports(m):
        return ((m>>((v-1)%5))&1,(m>>v)&1,
                (m>>(5+(v-2)%5))&1,(m>>(5+v))&1)
    ol,orr,il,ir=ports(sign);ol=1-ol;il=1-il
    pat=(ol^orr)+2*(ol^il)+4*(ol^ir)
    q,r,s,t=ports(clean)
    req=(1-q)+2*r+4*(1-s)+8*t
    state.append((16*pat[:,None]+req[None,:]).ravel())
states=np.stack(state,axis=1).astype(np.uint8)
assert states.shape==(524288,5)
tests=np.array([[(t>>k)&1 for k in range(128)] for t in tables],dtype=bool)
s=Solver(name="g4");nv=0
def new(n=1):
    global nv
    nv+=n
    return list(range(nv-n+1,nv+1))
def equivalence(ls):
    y=new()[0];s.add_clause([-y,*ls])
    for k in ls:s.add_clause([y,-k])
    return y
X=[];G=[];S=[]
for v in range(5):
    xs=new(len(tables));X.append(xs)
    clauses=CardEnc.equals(xs,1,top_id=nv,encoding=EncType.seqcounter)
    s.append_formula(clauses.clauses);nv=clauses.nv
    G.append([equivalence([xs[i] for i in group]) for group in groups])
    dic={};ss=[]
    for row in tests.T:
        k=row.tobytes()
        if k not in dic:dic[k]=equivalence([xs[j] for j in np.flatnonzero(row)])
        ss.append(dic[k])
    S.append(ss)
cls=np.column_stack([-np.array(S[v],dtype=np.int32)[states[:,v]] for v in range(5)])
cls=np.unique(cls,axis=0)
for a in cls:s.add_clause(a.tolist())
print("All sign/clean assignments:",len(states),"distinct master clauses:",len(cls),
      "construction seconds",round(time.monotonic()-t0,2),flush=True)

# For each occupancy vector give either universal colourability or an
# independently enumerated low-arm failure. A failed restriction is not a
# failed colouring. Group modulo rotations only (no implicit port flips).
def rotates(q):return {q[i:]+q[:i] for i in range(5)}
covered=Counter();unresolved=Counter();examples={};passed=[]
for q in sorted(it.product(range(3),repeat=5),key=lambda q:(-sum(q),q)):
    if q!=min(rotates(q)):continue
    ass=[G[v][h] for v,h in enumerate(q)]
    if not s.solve(assumptions=ass):
        covered[sum(q)]+=len(rotates(q));passed.append(q)
    else:
        m=set(s.get_model())
        ix=[next(k for k in groups[h] if X[v][k] in m) for v,h in enumerate(q)]
        assert not np.logical_and.reduce([tests[k,states[:,v]] for v,k in enumerate(ix)]).any()
        unresolved[sum(q)]+=len(rotates(q))
        examples.setdefault(sum(q),(q,ix))
print("Universally successful occupancy vectors, by number of expanded sites:",sorted(covered.items()))
print("Nonuniversal occupancy vectors, by number of expanded sites:",sorted(unresolved.items()))
print("Successful rotation representatives:",passed)
print("One restricted failure per available expansion count:",sorted(examples.items()),flush=True)
# Count 10-site expansion masks for which SOME perfect matching certifies
# every ordered substitution. Reversing the inner ring flips a port order,
# allowed because every port ordering was included.
import networkx as nx
P=nx.petersen_graph()
aut=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
good={z for q in passed for z in rotates(q)}
masks=Counter()
for mask in range(1024):
    if any(tuple(((mask>>p[v])&1)+((mask>>p[v+5])&1) for v in range(5)) in good for p in aut):
        masks[mask.bit_count()]+=1
print("Universally covered expansion-site masks allowing all six matchings:",sorted(masks.items()))

# Regardless of whether a whole occupancy vector passes, count exactly
# the restricted successes among 55^5 minimal double-expansion blocks for
# a fixed matching. Split 3+2 coordinates; pack the last two domains into
# a single arbitrary-precision bitset and recurse over projected witnesses.
# Use minimal *support boxes* on the first two assigned coordinates via
# grouped bitwise OR, implemented in C++ for the entire 83^5 product.
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess
src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Rect{U a,b;};
int main(){
    int n,m;cin>>n>>m;assert(n<=64);
    vector<array<U,2>> mask(128);
    for(auto &x:mask)cin>>x[0]; // n<=64
    // Last two coordinates: group the 524288 witnesses by their first
    // three local states. For fixed first two TYPES, accumulate a 3D
    // support relation, delaying expansion of its final type axis.
    struct W{unsigned char a,b,c,d,e;};
    vector<W> w(m);cin.get();cin.read((char*)w.data(),m*sizeof(W));
    vector<vector<int>> live(n);for(int i=0;i<m;i++)for(U b=mask[w[i].a][0];b;b&=b-1)live[__builtin_ctzll(b)].push_back(i);
    long long pass=0,all=1LL*n*n*n*n*n;
    // Precompute the (state on site 3, state on site 4) rectangle
    // unions for every possible state on site 2, given types 0 and 1.
    U full=n==64?~0ULL:(1ULL<<n)-1;
    for(int a=0;a<n;a++) {
        for(int b=0;b<n;b++) {
            U rel[128][128][2]={};
            for(int i:live[a]){
                auto r=w[i];if(!(mask[r.b][0]>>b&1))continue;
                rel[r.c][r.d][r.e/64]|=1ULL<<(r.e%64);
            }
            U ends[128][64]={};
            for(int c=0;c<128;c++)for(int d=0;d<128;d++){
                U e=0;
                for(int j=0;j<2&&e!=full;j++)for(U h=rel[c][d][j];h&&e!=full;h&=h-1)
                    e|=mask[64*j+__builtin_ctzll(h)][0];
                if(!e)continue;
                for(U h=mask[d][0];h;h&=h-1)ends[c][__builtin_ctzll(h)]|=e;
            }
            U result[64][64]={};
            for(int c=0;c<128;c++)for(U h=mask[c][0];h;h&=h-1){
                auto row=result[__builtin_ctzll(h)];
                for(int d=0;d<n;d++)row[d]|=ends[c][d];
            }
            for(int c=0;c<n;c++)for(int d=0;d<n;d++)pass+=__builtin_popcountll(result[c][d]);
        }
    }
    cout<<"minimal ordered double-block layouts "<<all<<" witnessed "<<pass<<" unrestricted-not-decided "<<all-pass<<"\n";
}
'''
with TemporaryDirectory(dir=".") as name:
    w=Path(name).resolve();(w/"count.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(w/"count.cpp"),"-o",str(w/"count")],check=True)
    mask=[sum(1<<j for j,k in enumerate(groups[2]) if tests[k,i]) for i in range(128)]
    inp=(f"55 {len(states)}\n"+" ".join(map(str,mask))+"\n").encode()+states.tobytes()
    print(subprocess.check_output([str(w/"count")],input=inp,timeout=140).decode().strip())
print("seconds",round(time.monotonic()-t0,2))
```
