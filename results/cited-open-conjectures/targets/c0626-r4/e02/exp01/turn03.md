```python
import itertools
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Rebuild the 70 residual pairs, retaining their capacities and orbit weights.
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
using Z=uint64_t;
constexpr int H=6561,N=H*H;
constexpr U DIRECT=1u<<21;
int pw[8]={1,9,81,729,6561,59049,531441,4782969};
int wt[H],sx[H],sy[H],face[2][2][H],tr[48][2][H];
struct Group {int count=0; bool needed=false; vector<int> partners,ids;};
unordered_map<U,int> grp[65];
vector<Group> groups;
int neg7(int x){return (x&1)|((x&42)<<1)|((x&84)>>1);}
U opp(U m){return (neg7(m&127)<<14)|(neg7((m>>7)&127)<<7)|neg7(m>>14);}
bool hit(U a,U b){return ((a|b)&DIRECT)||(opp(a)&b);}
int main(){
    for(int k=0;k<H;k++){
        int d[4],t=k;
        for(int i=0;i<4;i++,t/=9){d[i]=t%9;wt[k]+=d[i];}
        sx[k]=d[1]+d[3];sy[k]=d[2]+d[3];
        face[0][0][k]=d[0]+9*d[2];face[0][1][k]=d[1]+9*d[3];
        face[1][0][k]=d[0]+9*d[1];face[1][1][k]=d[2]+9*d[3];
    }
    int perm[3]={0,1,2},ng=0;
    do{
        for(int flip=0;flip<8;flip++,ng++)
            for(int side=0;side<2;side++)for(int k=0;k<H;k++){
                int t=k,res=0;
                for(int j=0;j<4;j++,t/=9){
                    int v=4*side+j,o=flip;
                    for(int i=0;i<3;i++)if(v&(1<<i))o^=1<<perm[i];
                    res+=pw[o]*(t%9);
                }
                tr[ng][side][k]=res;
            }
    }while(next_permutation(perm,perm+3));
    int r[9][9][9]={};
    r[0][0][0]=1;
    for(int i=0;i<3;i++)for(int s=1;s<=2;s++){
        int v[3]={};v[i]=3*s;r[v[0]][v[1]][v[2]]=1<<(2*i+s);
    }
    vector<U> m(N);
    for(int h=0;h<H;h++)for(int l=0;l<H;l++){
        int n=wt[l]+wt[h];
        if(n==0||n>36||n%9)continue;
        int b=r[(sx[l]+sx[h])%9][(sy[l]+sy[h])%9][wt[h]%9];
        m[h*H+l]=n==36?(b==1?DIRECT:0):(U(b)<<(7*(n/9-1)));
    }
    for(int s=1;s<N;s*=9)for(int j=0;j<N;j+=9*s)
        for(int k=j+s;k<j+9*s;k++)m[k]|=m[k-s];
    for(int h=0;h<H;h++)for(int l=0;l<H;l++){
        int n=wt[h]+wt[l];U mask=m[h*H+l];
        if(n<4||(mask&DIRECT))continue;
        auto [it,added]=grp[n].emplace(mask,groups.size());
        if(added)groups.emplace_back();
        ++groups[it->second].count;
    }
    Z initial=0;
    for(int b=34;b<=64;b++)for(auto [mb,gb]:grp[b]){
        U f=opp(mb);
        for(auto [ma,ga]:grp[68-b])if(!(ma&f)){
            groups[gb].partners.push_back(ga);
            groups[ga].needed=true;
            initial+=Z(groups[ga].count)*groups[gb].count*(b==34?1:2);
        }
    }
    for(auto &g:groups)if(g.needed)g.ids.reserve(g.count);
    for(int h=0;h<H;h++)for(int l=0;l<H;l++){
        int n=wt[h]+wt[l],id=h*H+l;
        if(n<4||n>34||(m[id]&DIRECT))continue;
        auto &g=groups[grp[n].at(m[id])];
        if(g.needed)g.ids.push_back(id);
    }
    vector<bool> seen(N);
    Z base=0,remain=0;
    for(int h=0;h<H;h++)for(int l=0;l<H;l++){
        int b=wt[h]+wt[l],id=h*H+l;
        if(b<34||seen[id]||(m[id]&DIRECT))continue;
        const auto &partners=groups[grp[b].at(m[id])].partners;
        if(partners.empty())continue;
        int orbit=0;
        for(int g=0;g<48;g++){
            int t=tr[g][0][l]+tr[g][1][h];
            if(!seen[t]){seen[t]=true;++orbit;}
        }
        int mult=orbit*(b==34?1:2),hb[2][2];
        for(int i=0;i<2;i++)for(int j=0;j<2;j++)
            hb[i][j]=(face[i][j][l]+81*face[i][j][h])*H;
        for(int ga:partners)for(int a:groups[ga].ids){
            base+=mult;
            int al=a%H,ah=a/H;
            if(hit(m[al+H*l],m[ah+H*h]))continue;
            bool ruled=false;
            for(int i=0;i<2;i++){
                int f0=face[i][0][al]+81*face[i][0][ah]+hb[i][0];
                int f1=face[i][1][al]+81*face[i][1][ah]+hb[i][1];
                if(hit(m[f0],m[f1])){ruled=true;break;}
            }
            if(!ruled){printf("%d %d %d\n",mult,a,id);remain+=mult;}
        }
    }
    return !(base==initial && initial==6109602624ull && remain==3952);
}
'''
with tempfile.TemporaryDirectory(prefix="cube9_finish_") as tmp:
    p = Path(tmp)
    (p/"r.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    str(p/"r.cpp"), "-o", str(p/"r")], check=True)
    lines = subprocess.check_output([str(p/"r")], timeout=245, text=True).splitlines()

sym = np.array([[flip ^ sum(((v >> i) & 1) << perm[i] for i in range(4))
                 for v in range(16)]
                for perm in itertools.permutations(range(4)) for flip in range(16)])
orbits = {}
weight = 0
for line in lines:
    mult, a, b = map(int, line.split())
    c = np.array([half // 9**j % 9 for half in (a,b) for j in range(8)])
    assert sum(c) == 68
    images = sorted(set(map(tuple, c[sym].tolist())))
    orbits.setdefault(images[0], np.array(images, dtype=np.int16))
    weight += mult
assert len(lines) == 70 and weight == sum(map(len, orbits.values())) == 3952
print("Residual:", weight, "labeled capacities in", len(orbits), "full cube orbits")

# Enumerate ALL projected x. In each four-cell slice, fix its length and
# bucket by the remaining two coordinate residues. Join opposite buckets.
layer = {}
for n in range(0,37,9):
    layer[n] = {}
    for a,b,c in itertools.product(range(17), repeat=3):
        d = n-a-b-c
        if 0 <= d <= 16:
            layer[n].setdefault(((b+d)%9,(c+d)%9), []).append((a,b,c,d))
X = []
for j in range(0,37,9):
    for (r,s), ls in layer[36-j].items():
        hs = layer[j].get(((-r)%9,(-s)%9), ())
        X.extend(l+h for l in ls for h in hs)
X.sort(key=lambda x: (sum(t*t for t in x),x))
X = np.array(X, dtype=np.int16)
V = np.array([[(v>>i)&1 for i in range(4)] for v in range(16)])
assert np.all(X.sum(axis=1)==36) and not np.any((X @ V[:8,:3])%9)
print("Projected witnesses with each x_u <= 16:",len(X))

def fits(x,c):
    a,b = c[...,:8],c[...,8:]
    A = np.maximum(0,x-a).sum(axis=-1)
    B = np.minimum(x,b).sum(axis=-1)
    return (x <= a+b).all(axis=-1) & (A <= 9*(B//9))

alive = dict(orbits)
avoiders = set()
while alive:
    c = min(alive)
    which = np.flatnonzero(fits(X,np.array(c)))
    if not len(which):
        avoiders.add(c)
        del alive[c]
        continue
    x = X[which[0]]
    # Testing the full capacity orbit against x applies every symmetric cut.
    gone = [k for k,images in alive.items() if fits(x,images).any()]
    assert c in gone
    print("Projected cut",x.tolist(),"excludes",sum(len(alive[k]) for k in gone),
          "remaining labeled capacities")
    for k in gone:
        del alive[k]

# Independent indexed coefficient for EVERY residual orbit. Each half has at
# most 64 terms: each fixed-length binomial coefficient fits in uint64.
# Cast to Python integers before joining the two halves.
def half_dp(c):
    F = np.zeros((min(36,sum(c))+1,9,9,9),dtype=np.uint64)
    F[0,0,0,0]=1
    for v,m in enumerate(c):
        delta = tuple(int(t) for t in V[v,:3])
        for _ in range(m):
            F[1:] += np.roll(F[:-1], delta, axis=(1,2,3))
    return F

inv = (-np.arange(9))%9
neg = np.arange(729).reshape(9,9,9)[np.ix_(inv,inv,inv)].ravel()
def coefficient(c):
    F,H = half_dp(c[:8]),half_dp(c[8:])
    return sum(int(F[36-j].ravel().astype(object) @ H[j].ravel()[neg].astype(object))
               for j in range(0,37,9) if j<len(H) and 36-j<len(F))

counts = {c:coefficient(c) for c in orbits}
assert {c for c,n in counts.items() if n==0} == avoiders
print("Zero-coefficient labeled capacities:",sum(len(orbits[c]) for c in avoiders))
for c in sorted(avoiders):
    print("COUNTEREXAMPLE:",c,"N36 =",counts[c])
c = min(counts,key=lambda k:(counts[k],k))
print("Residual indexed N36 range:",counts[c],max(counts.values()))
print("Minimizing residual capacity, binary vertex order 0..15:",c)
if counts[c]:
    caps = np.array(c)
    x = X[np.flatnonzero(fits(X,caps))[0]]
    z = np.maximum(0,x-caps[:8])
    upper = np.minimum(x,caps[8:])
    A,B = int(z.sum()),int(upper.sum())
    need = (-A)%9
    for i in range(8):
        add = min(need,int(upper[i]-z[i]))
        z[i] += add
        need -= add
    y = np.r_[x-z,z]
    assert need==0 and np.all((0<=y)&(y<=caps)) and y.sum()==36 and not np.any((y@V)%9)
    print("Its x:",x.tolist(),"interval:",(A,B),"lift:",y.tolist(),
          "integer coordinate sums:",(y@V).tolist())
```
