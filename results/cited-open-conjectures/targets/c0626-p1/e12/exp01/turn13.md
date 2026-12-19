```python
from itertools import combinations, permutations, product
from collections import Counter
import os, subprocess, tempfile
import numpy as np

# Independent audit of the geometric constants needed for a conclusion.
# Build both target sets directly from the 105 matchings, not from their
# coordinate-type descriptions. IDs are the first six ternary digits,
# big-endian; the seventh coordinate makes their sum zero.
P = np.array(list(product(range(3), repeat=6)), dtype=np.int16)
V = np.column_stack((P, -P.sum(axis=1)%3))
pw = 3**np.arange(5,-1,-1)
def match(a):
    if not a:
        yield ()
    else:
        for j in range(1,len(a)):
            for ps in match(a[1:j]+a[j+1:]):
                yield ((a[0],a[j]),)+ps
I = np.eye(7,dtype=np.int16)
D = I-1
G = np.zeros((2,729), dtype=bool)
nf = 0
for u in range(7):
    for ps in match([i for i in range(7) if i!=u]):
        M = np.array([I[i]-I[j] for i,j in ps])
        K = np.array(list(product(range(3),repeat=3)),dtype=np.int16)@M
        for g in (0,1):
            ids = ((K-g*D[u])[:,:6]%3)@pw
            assert len(set(ids))==27
            G[g,ids] = True
        nf += 1
assert nf==105
assert np.array_equal(G[0],(V==1).sum(axis=1)==(V==2).sum(axis=1))
assert np.array_equal(G[1],(V==0).sum(axis=1)==1+(V==2).sum(axis=1))
print("Explicit matching unions G8,G7:",G.sum(axis=1).tolist(),flush=True)

# Audit the single-flat bounds by computing quotient fiber histograms
# of the target points using all rank-(6-d) quotient maps in RREF.
for d in (3,4):
    q = 6-d
    qq = 3**np.arange(q-1,-1,-1)
    hist = Counter()
    for piv in combinations(range(6),q):
        free = [(i,j) for i in range(q) for j in range(piv[i]+1,6) if j not in piv]
        pars = np.array(list(product(range(3),repeat=len(free))),dtype=np.int16)
        for block in np.array_split(pars,(len(pars)+95)//96):
            A = np.zeros((len(block),q,6),dtype=np.int16)
            A[:,np.arange(q),piv] = 1
            for j,(a,b) in enumerate(free): A[:,a,b] = block[:,j]
            y = ((A@P[G[0]].T)%3).transpose(0,2,1)@qq
            for row in y:
                hist.update(map(int,3**d-np.bincount(row,minlength=3**q)))
    print("G8 affine dimension",d,"flats examined",sum(hist.values()),
          "maximum holes",max(hist),"extremal flats",hist[max(hist)],flush=True)
    assert max(hist)=={3:23,4:54}[d]

# Recheck cube capacities by translation intersections, independently of
# the midpoint-bucket/stabilizer DFS. Classify just the first UNORDERED
# pair of generator lines under S7. Try all completions of every orbit
# representative, even those with line IDs smaller than either starter.
add = ((P[:,None]+P[None,:])%3)@pw
neg = ((-P)%3)@pw
rep = np.minimum(np.arange(729),neg)
lines = np.flatnonzero((rep==np.arange(729))&(rep!=0))
lid = np.full(729,-1,dtype=np.int16)
lid[lines] = np.arange(364)
lid = lid[rep]
sym = np.stack([lid[V[lines][:,p[:6]]@pw] for p in permutations(range(7))])
seen = np.zeros((364,364),dtype=bool)
starters = []
for i,j in combinations(range(364),2):
    if seen[i,j]: continue
    a,b = sym[:,i],sym[:,j]
    seen[np.minimum(a,b),np.maximum(a,b)] = True
    starters.append((i,j))
assert int(seen.sum())==364*363//2
print("Unordered starter-pair orbits:",len(starters),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using S=short;
using Set=vector<S>;
short A[729][729],negv[729],lines[364],holes[2][729];
int best[6],pick[6],witness[6][5],nstarts;
template<class T> void get(T &x){if(fread(&x,1,sizeof(x),stdin)!=sizeof(x))exit(2);}
struct Span{
    Set v{0};bitset<729> has;
    Span(){has[0]=1;}
    Span(const Span& a,int h):v(a.v),has(a.has){
        for(int x:a.v){
            int u=A[h][x],w=A[negv[h]][x];
            has[u]=has[w]=1;v.push_back(u);v.push_back(w);
        }
    }
};
Set shrink(const Set& e,const bitset<729>& membership,int h){
    Set r;
    for(int x:e)if(membership[A[h][x]])r.push_back(A[negv[h]][x]);
    return r;
}
void solve(const Set& e,const Span& span,int k,int lo){
    if(k>=4 && int(e.size())>best[k]){
        best[k]=e.size();copy(pick,pick+k,witness[k]);
    }
    if(k==5 || e.size()<2)return;
    if(k==4 && int(e.size())<=best[5])return;
    if(k<4 && int(e.size())<=min(best[4],best[5]))return;
    bitset<729> member;
    for(int x:e)member[x]=1;
    for(int j=lo;j<364;j++){
        int h=lines[j];if(span.has[h])continue;
        Set r=shrink(e,member,h);
        if(r.empty())continue;
        pick[k]=h;
        if(k==4){
            if(int(r.size())>best[5]){
                best[5]=r.size();copy(pick,pick+5,witness[5]);
            }
        }else solve(r,Span(span,h),k+1,j+1);
    }
}
int main(){
    get(A);get(negv);get(lines);get(holes);get(nstarts);
    vector<array<S,2>> starts(nstarts);
    for(auto &p:starts)get(p);
    for(int g=0;g<2;g++){
        fill(best,best+6,0);
        Set e;bitset<729> initial;
        for(int x=0;x<729;x++)if(holes[g][x]){e.push_back(x);initial[x]=1;}
        for(auto p:starts){
            int h=lines[p[0]],v=lines[p[1]];
            pick[0]=h;pick[1]=v;
            Set one=shrink(e,initial,h);bitset<729> b;for(int x:one)b[x]=1;
            solve(shrink(one,b,v),Span(Span(Span(),h),v),2,0);
        }
        for(int k=4;k<=5;k++){
            printf("%d %d %d",g,k,best[k]);
            for(int i=0;i<k;i++)printf(" %d",witness[k][i]);
            puts("");
        }
    }
}
'''
def shorts(a):
    return np.ascontiguousarray(a,dtype=np.int16).tobytes()
data=b"".join(shorts(a) for a in (add,neg,lines,~G))
data+=np.intc(len(starters)).tobytes()+shorts(starters)
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"audit")
    subprocess.run(["c++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    text=subprocess.check_output([exe],input=data,timeout=235).decode()
for row in text.splitlines():
    g,k,count,*gens=map(int,row.split())
    corners=((np.array(list(product((1,2),repeat=k)))@P[gens])%3)@pw
    assert len(set(corners))==2**k
    centers=np.flatnonzero((~G[g,add[:,corners]]).all(axis=1))
    assert len(centers)==count=={(0,4):7,(1,4):11,(0,5):3,(1,5):1}[g,k]
    print("G%d independent %d-cube: maximum centers %d; generator IDs %s; center IDs %s"
          %(8-g,k,count,gens,centers.tolist()),flush=True)
```
