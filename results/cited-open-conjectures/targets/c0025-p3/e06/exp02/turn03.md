```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from itertools import combinations
from math import prod
import json, random, subprocess
import numpy as np

work = Path("f4-sp8-d5qd8iq0")
assert (work / "action.npz").is_file()
H = 2**16 * prod(2**d-1 for d in (2,4,6,8))
rng = random.Random(69888)

def pmul(a,b):
    v = 0
    while b:
        if b&1: v ^= a
        a <<= 1
        b >>= 1
    return v

def rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def reciprocal(p):
    return int(bin(p)[2:][::-1],2)

irreducibles = []
for p in range(3,512,2):
    if all(rem(p,r) for r in irreducibles if 2*(r.bit_length()-1) <= p.bit_length()-1):
        irreducibles.append(p)
blocks = []
for p in irreducibles:
    q = p
    k = 1
    while q.bit_length() <= 9:
        blocks.append((q.bit_length()-1,p,k,q))
        q = pmul(q,p)
        k += 1
blocks.sort()

def types(n,start=0):
    if n == 0:
        yield []
    for j in range(start,len(blocks)):
        d = blocks[j][0]
        if d > n: break
        for tail in types(n-d,j):
            yield [blocks[j]]+tail

def lintab(cols):
    t = [0]
    for c in cols: t += [v^c for v in t]
    return t

def echelon(rows):
    piv = {}
    for v in rows:
        while v:
            j = v.bit_length()-1
            if j not in piv:
                piv[j] = v
                break
            v ^= piv[j]
    return piv

ij = list(combinations(range(8),2))
def wedge(x,y):
    return sum(((((x>>i)&(y>>j)) ^ ((x>>j)&(y>>i))) & 1)<<k
               for k,(i,j) in enumerate(ij))

def invariant_forms(A):
    piv = echelon([wedge(A[i],A[j])^(1<<k) for k,(i,j) in enumerate(ij)])
    basis = []
    for j in range(28):
        if j in piv: continue
        v = 1<<j
        for k,r in sorted(piv.items()):
            if (r&v).bit_count()%2: v ^= 1<<k
        basis.append(v)
    return basis

def gramrows(f):
    b = [0]*8
    for k,(i,j) in enumerate(ij):
        if (f>>k)&1:
            b[i] |= 1<<j
            b[j] |= 1<<i
    return b

def standard_rep(at,btab):
    def pair(x,y): return (btab[x]&y).bit_count()%2
    vs = [1<<i for i in range(8)]
    basis = []
    while vs:
        x = vs.pop(0)
        y = vs.pop(next(i for i,v in enumerate(vs) if pair(x,v)))
        basis.extend((x,y))
        vs = [v ^ (x if pair(v,y) else 0) ^ (y if pair(v,x) else 0) for v in vs]
    coord = {v:i for i,v in enumerate(lintab(basis))}
    return [coord[at[v]] for v in basis]

# Fingerprint: for every vector v, record its minimal polynomial, its
# (A-I)-height, and B(v,A^j v), 1 <= j <= 8. Distinct fingerprints prove
# nonconjugacy. Completeness will be checked by the class equation, not
# assumed from the fingerprint or the sampling of invariant forms.
par = np.array([v.bit_count()%2 for v in range(256)],dtype=np.uint8)
elts = np.arange(256,dtype=np.uint8)
records = []
ntypes = 0
for typ in types(8):
    cnt = Counter((p,k) for d,p,k,q in typ)
    if any(cnt[reciprocal(p),k]!=c or (p==3 and k%2 and c%2)
           for (p,k),c in list(cnt.items())): continue
    typ.sort(reverse=True)
    A = []
    active = []
    for d,p,k,q in typ:
        s = len(A)
        A.extend([1<<(s+j+1) for j in range(d-1)]+[(q^(1<<d))<<s])
        if q!=3: active.append(q)
    at = lintab(A)
    arr = np.array(at,dtype=np.uint8)
    powers = [elts]
    for j in range(8): powers.append(arr[powers[-1]])
    ev = [np.zeros(256,dtype=np.uint8)]
    mp = np.zeros(256,dtype=np.uint32)
    for p in range(1,512):
        bit = p & -p
        ev.append(ev[p^bit]^powers[bit.bit_length()-1])
        mp[(mp==0)&(ev[-1]==0)] = p
    assert np.all(mp)
    height = np.zeros(256,dtype=np.uint32)
    image = elts
    for j in range(1,9):
        image = np.unique(arr[image]^image)
        height[image] = j
    fixedpart = (9*mp+height)*256
    forms = invariant_forms(A)
    if len(forms) <= 10:
        trial = lintab(forms)
    else:
        halves = [lintab(forms[:len(forms)//2]),lintab(forms[len(forms)//2:])]
        trial = (rng.choice(halves[0])^rng.choice(halves[1]) for _ in range(1536))
    fingerprints = set()
    for f in trial:
        B = gramrows(f)
        if len(echelon(B)) != 8: continue
        bt = lintab(B)
        cov = np.array(bt,dtype=np.uint8)
        pattern = np.zeros(256,dtype=np.uint8)
        for j in range(8): pattern |= par[cov & powers[j+1]] << j
        sig = np.sort(fixedpart+pattern).tobytes()
        if sig in fingerprints: continue
        fingerprints.add(sig)
        records.append(dict(A=A,B=B,active=active,rep=standard_rep(at,bt),
                            blocks=[q for d,p,k,q in typ]))
    ntypes += 1

# Count symplectic centralizers exactly. The companion blocks other than
# isolated identity blocks span U, with U+ker(A-I)=V. Enumerate commuting
# isometric embeddings on U by the images of their cyclic generators.
# Every symplectic extension commutes: it preserves im(A-I)=(A-I)U and
# hence ker(A-I)=im(A-I)^perp. Witt's lemma counts the extensions equally.
cpp = r'''
#include <array>
#include <vector>
#include <iostream>
#include <cassert>
using namespace std;
using ll=long long;
int A[8],B[8],at[256],bt[256],deg[4],off[4],sel[4],nb,n;
struct Option { array<int,8> v{}; };
vector<Option> opts[4];
vector<unsigned char> ok[4][4];
int form(int x,int y){return __builtin_parity(unsigned(bt[x]&y));}
bool independent(const int* v,int len){
    int piv[8]={};
    for(int j=0;j<len;j++){
        int x=v[j];
        while(x){
            int k=31-__builtin_clz(unsigned(x));
            if(!piv[k]){piv[k]=x;break;}
            x^=piv[k];
        }
        if(!x)return false;
    }
    return true;
}
ll countmaps(int b){
    if(b==nb){
        if(n==8)return 1; // Full nondegenerate target Gram matrix.
        int v[8], k=0;
        for(int i=0;i<nb;i++)for(int j=0;j<deg[i];j++)
            v[k++]=opts[i][sel[i]].v[j];
        return independent(v,k);
    }
    ll s=0;
    for(int t=0;t<(int)opts[b].size();t++){
        bool good=true;
        for(int i=0;i<b && good;i++)
            good=ok[b][i][t*opts[i].size()+sel[i]];
        if(good){sel[b]=t;s+=countmaps(b+1);}
    }
    return s;
}
int main(){
    int nr; cin>>nr;
    for(int row=0;row<nr;row++){
        for(auto& x:A)cin>>x;
        for(auto& x:B)cin>>x;
        for(int x=1;x<256;x++){
            int b=__builtin_ctz(unsigned(x));
            at[x]=at[x&(x-1)]^A[b];
            bt[x]=bt[x&(x-1)]^B[b];
        }
        cin>>nb; n=0;
        for(int b=0;b<nb;b++){
            int p;cin>>p;
            int d=31-__builtin_clz(unsigned(p));
            deg[b]=d;off[b]=n;n+=d;
            opts[b].clear();
            for(int w=1;w<256;w++){
                Option o;
                int v=w,z=0;
                for(int j=0;j<d;j++){
                    o.v[j]=v;
                    if((p>>j)&1)z^=v;
                    v=at[v];
                }
                if(v!=z || !independent(o.v.data(),d))continue;
                bool good=true;
                for(int i=0;i<d;i++)for(int j=0;j<i;j++)
                    if(form(o.v[i],o.v[j])!=form(1<<(off[b]+i),1<<(off[b]+j)))
                        good=false;
                if(good)opts[b].push_back(o);
            }
            for(int h=0;h<b;h++){
                auto& table=ok[b][h];table.clear();
                for(auto& o:opts[b])for(auto& u:opts[h]){
                    bool good=true;
                    for(int i=0;i<d && good;i++)for(int j=0;j<deg[h] && good;j++)
                        good=form(o.v[i],u.v[j])==form(1<<(off[b]+i),1<<(off[h]+j));
                    table.push_back(good);
                }
            }
        }
        ll embs=1, H=47377612800LL;
        for(int i=0;i<n;i++){
            int mask=(1<<i)-1, bad=0;
            for(int x=0;x<=mask;x++)
                if(((bt[x]^B[i])&mask)==0)bad++;
            embs*=((1<<(8-i))-bad);
        }
        assert(H%embs==0);
        ll c=countmaps(0)*(H/embs);
        assert(c>0 && H%c==0);
        cout<<c<<'\n';
    }
}'''
with TemporaryDirectory(dir=work) as td:
    path = Path(td)
    (path/"count.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(path/"count.cpp"),"-o",str(path/"count")],
                   check=True)
    inp = [str(len(records))]
    for r in records:
        inp.append(" ".join(map(str,r["A"]+r["B"]+[len(r["active"])]+r["active"])))
    sizes = list(map(int,subprocess.check_output([str(path/"count")],
                     input="\n".join(inp),text=True,timeout=140).split()))
assert len(sizes)==len(records)
for r,c in zip(records,sizes):
    r["centralizer"]=c
    r["size"]=H//c
total=sum(r["size"] for r in records)
(work/"spclasses.json").write_text(json.dumps(records))
print("GL types tested:",ntypes,"certified pairwise nonconjugate Sp classes:",len(records))
print("Sum of subgroup class sizes:",total,"target:",H,"unaccounted:",H-total)
print("Centralizer orders with multiplicities:",sorted(Counter(sizes).items()))
```
